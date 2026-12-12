import SPEta.Syntax.SizeAndPairs

/-!
# The reduction `RedLR` and the relation `ApproxS`

* `ApproxS` (written `≈′`): two terms of the same shape, except that an argument of `D` or of `D a`
  (`InScope`) may be replaced by a convertible locally closed term.
* `RedLR`: β, the projections `F (D a b) → a` and `S (D a b) → b`, the rule `l` (`spl`):
  `D (F x) y → x` if `S x` is convertible to `y`, the rule `r` (`spr`): `D y (S x) → x` if `F x`
  is convertible to `y`, and η up to `≈′` (`etaA`): `λx.M` reduces to `N` if `M ≈′ N x` for
  fresh `x`.
* `UNUpTo n`: uniqueness of normal forms (`NF`) for terms of size at most `n`.

## Main results

* `redLR_conv`: `RedLR` is contained in `Conv`.
* `not_redLR_of_nf`: under `UNUpTo n`, a normal form of size at most `n + 1` has no `RedLR` step.
* `approxS_nf_eq`: under `UNUpTo n`, locally closed normal forms of size at most `n + 1`
  related by `≈′` are equal (induction on `≈′`).
-/

namespace SPEta

open PreTerm (openRec lc fv closeRec sz openRec_lc)

set_option autoImplicit false

namespace LRSystem

/-! ## Variable lemmas -/

lemma fv_openRec_sub (x : ℕ) : ∀ (t : PreTerm) (k : ℕ),
    fv (openRec k (.fvar x) t) ⊆ fv t ∪ {x}
  | .bvar i, k => by
    by_cases h : i = k <;> simp [openRec, fv, h]
  | .fvar _, _ | .D, _ | .F, _ | .S, _ => by simp [openRec, fv]
  | .abs t, k => by simpa [openRec, fv] using fv_openRec_sub x t (k + 1)
  | .app t u, k => by
    have h1 := fv_openRec_sub x t k; have h2 := fv_openRec_sub x u k
    intro y hy
    simp only [openRec, fv, Finset.mem_union] at hy
    rcases hy with hy | hy
    · exact Finset.mem_union.mpr (by
        rcases Finset.mem_union.mp (h1 hy) with h | h
        · exact .inl (Finset.mem_union.mpr (.inl h))
        · exact .inr h)
    · exact Finset.mem_union.mpr (by
        rcases Finset.mem_union.mp (h2 hy) with h | h
        · exact .inl (Finset.mem_union.mpr (.inr h))
        · exact .inr h)

lemma fv_sub_openRec (s : PreTerm) : ∀ (t : PreTerm) (k : ℕ), fv t ⊆ fv (openRec k s t)
  | .bvar _, _ | .D, _ | .F, _ | .S, _ => by simp [fv]
  | .fvar _, _ => by simp [openRec, fv]
  | .abs t, k => by simpa [openRec, fv] using fv_sub_openRec s t (k + 1)
  | .app t u, k => by
    simp only [openRec, fv]
    exact Finset.union_subset_union (fv_sub_openRec s t k) (fv_sub_openRec s u k)

lemma substVar_back {z w : ℕ} : ∀ {u : PreTerm}, w ∉ fv u →
    substVar w (.fvar z) (substVar z (.fvar w) u) = u
  | .bvar _, _ | .D, _ | .F, _ | .S, _ => rfl
  | .fvar y, hw => by
    simp only [fv, Finset.mem_singleton] at hw
    by_cases hy : y = z
    · subst hy; simp [substVar]
    · simp [substVar, hy, Ne.symm hw]
  | .abs t, hw => by simp only [fv] at hw; simp [substVar, substVar_back hw]
  | .app t u, hw => by
    simp only [fv, Finset.mem_union, not_or] at hw
    simp [substVar, substVar_back hw.1, substVar_back hw.2]

lemma notMem_substVar {z w : ℕ} (hzw : z ≠ w) : ∀ u : PreTerm,
    z ∉ fv (substVar z (.fvar w) u)
  | .bvar _ | .D | .F | .S => by simp [substVar, fv]
  | .fvar y => by
    by_cases hy : y = z
    · simp [substVar, fv, hy, hzw]
    · simp only [substVar, hy, ite_false, fv, Finset.mem_singleton]; exact Ne.symm hy
  | .abs t => by simpa [substVar, fv] using notMem_substVar hzw t
  | .app t u => by
    simp only [substVar, fv, Finset.mem_union, not_or]
    exact ⟨notMem_substVar hzw t, notMem_substVar hzw u⟩

lemma sz_substVar_fvar (z w : ℕ) : ∀ u : PreTerm, sz (substVar z (.fvar w) u) = sz u
  | .bvar _ | .D | .F | .S => rfl
  | .fvar y => by by_cases hy : y = z <;> simp [substVar, sz, hy]
  | .abs t => by simp [substVar, sz, sz_substVar_fvar z w t]
  | .app t u => by simp [substVar, sz, sz_substVar_fvar z w t, sz_substVar_fvar z w u]

lemma NF.rename {u : PreTerm} (hn : NF u) (z : ℕ) {w : ℕ} (hw : w ∉ fv u) :
    NF (substVar z (.fvar w) u) := by
  rintro ⟨r, hr⟩
  have h := Red.substVar w (.fvar z) hr
  rw [substVar_back hw] at h
  exact hn ⟨_, h⟩

lemma Conv.substVar_of_lc (x : ℕ) {s : PreTerm} (hs : lc s) {t u : PreTerm} (h : Conv t u) :
    Conv (substVar x s t) (substVar x s u) := by
  induction h with
  | red h => exact .red (Red.substVar x hs h)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## The relation `ApproxS` (`≈′`) -/

/-- `D` or `D a`: the heads whose next argument (a component of a possibly unsaturated pair) is in
the scope of `≈′`. -/
def InScope (t : PreTerm) : Prop := t = .D ∨ ∃ a, t = .app .D a

/-- `≈′`: same shape, except that an argument of a head in `InScope` (a component of a possibly
unsaturated pair `D a b`) may be replaced by a convertible locally closed term. -/
inductive ApproxS : PreTerm → PreTerm → Prop where
  | refl (t : PreTerm) : ApproxS t t
  | app {t t' u u' : PreTerm} : ApproxS t t' → ApproxS u u' → ApproxS (.app t u) (.app t' u')
  | appC {t t' u u' : PreTerm} : ApproxS t t' → InScope t → lc u → lc u' → Conv u u' →
      ApproxS (.app t u) (.app t' u')
  | abs (L : Finset ℕ) (t t' : PreTerm) :
      (∀ x ∉ L, ApproxS (t ^ PreTerm.fvar x) (t' ^ PreTerm.fvar x)) → ApproxS (.abs t) (.abs t')

lemma ApproxS.D_right {t : PreTerm} (h : ApproxS t .D) : t = .D := by
  cases h; rfl

lemma ApproxS.lc_fwd {t t' : PreTerm} (h : ApproxS t t') : lc t → lc t' := by
  induction h with
  | refl => exact id
  | app _ _ ih1 ih2 => intro hl; cases hl with | app h1 h2 => exact .app (ih1 h1) (ih2 h2)
  | appC _ _ _ hu' _ ih1 => intro hl; cases hl with | app h1 _ => exact .app (ih1 h1) hu'
  | abs L t t' _ ih =>
    intro hl
    cases hl with
    | abs L' _ hb =>
      exact .abs (L ∪ L') _ fun x hx => by
        simp only [Finset.mem_union, not_or] at hx
        exact ih x hx.1 (hb x hx.2)

lemma ApproxS.conv {t t' : PreTerm} (h : ApproxS t t') : lc t → Conv t t' := by
  induction h with
  | refl => exact fun _ => .refl _
  | app h1 h2 ih1 ih2 =>
    intro hl
    cases hl with
    | app l1 l2 => exact Conv.app_cong l1 (h2.lc_fwd l2) (ih1 l1) (ih2 l2)
  | appC _ _ _ hu' hc ih1 =>
    intro hl
    cases hl with
    | app l1 _ => exact Conv.app_cong l1 hu' (ih1 l1) hc
  | abs L t t' _ ih =>
    intro hl
    cases hl with
    | abs L' _ hb =>
      exact Conv.abs_cong (L ∪ L') t t' fun x hx => by
        simp only [Finset.mem_union, not_or] at hx
        exact ih x hx.1 (hb x hx.2)

lemma ApproxS.fvar_right {t : PreTerm} {z : ℕ} (h : ApproxS t (.fvar z)) : t = .fvar z := by
  cases h; rfl

/-! ## The reduction `RedLR`, with η up to `≈′` -/

/-- β, the projections, `l` (`spl`), `r` (`spr`), and η up to `≈′` (`etaA`), in any context. -/
inductive RedLR : PreTerm → PreTerm → Prop where
  | beta {t u : PreTerm} : lc (.abs t) → lc u → RedLR (.app (.abs t) u) (t ^ u)
  | fst {t u : PreTerm} : lc t → lc u → RedLR (.app .F (.app (.app .D t) u)) t
  | snd {t u : PreTerm} : lc t → lc u → RedLR (.app .S (.app (.app .D t) u)) u
  /-- η up to `≈′`: `λx.M` reduces to `N` if `M ≈′ N x` for fresh `x` (so `x ∉ fv N`). -/
  | etaA (L : Finset ℕ) {t t' : PreTerm} : lc (.abs t) → lc t' →
      (∀ z ∉ L, ApproxS (t ^ PreTerm.fvar z) (.app t' (.fvar z))) → RedLR (.abs t) t'
  | spl {x y : PreTerm} : lc x → lc y → Conv (.app .S x) y →
      RedLR (.app (.app .D (.app .F x)) y) x
  | spr {x y : PreTerm} : lc x → lc y → Conv (.app .F x) y →
      RedLR (.app (.app .D y) (.app .S x)) x
  | abs (L : Finset ℕ) (t t' : PreTerm) :
      (∀ x ∉ L, RedLR (t ^ PreTerm.fvar x) (t' ^ PreTerm.fvar x)) → RedLR (.abs t) (.abs t')
  | appL {t t' u : PreTerm} : RedLR t t' → lc u → RedLR (.app t u) (.app t' u)
  | appR {t u u' : PreTerm} : lc t → RedLR u u' → RedLR (.app t u) (.app t u')

/-! ## `RedLR` is contained in `Conv` -/

lemma openTerm_app_bvar {t : PreTerm} (ht : lc t) (z : ℕ) :
    (PreTerm.app t (.bvar 0)) ^ PreTerm.fvar z = .app t (.fvar z) := by
  show openRec 0 _ _ = _
  simp [openRec, openRec_lc ht]

theorem redLR_conv {t u : PreTerm} (h : RedLR t u) : Conv t u := by
  induction h with
  | beta h1 h2 => exact .red (.beta h1 h2)
  | fst h1 h2 => exact .red (.fst h1 h2)
  | snd h1 h2 => exact .red (.snd h1 h2)
  | @etaA L t t' hl ht' hA =>
    refine .trans (Conv.abs_cong L t (.app t' (.bvar 0)) fun z hz => ?_) (.red (.eta ht'))
    rw [openTerm_app_bvar ht']
    exact (hA z hz).conv (openTerm_lc_body hl (.fvar z))
  | spl hx _ hc =>
    exact .trans (Conv.appR (.app .D (.app .F hx)) hc.symm) (.red (.sp hx))
  | spr hx hy hc =>
    exact .trans (Conv.app_cong (.app .D hy) (.app .S hx)
      (Conv.appR .D hc.symm) (.refl _)) (.red (.sp hx))
  | abs L t t' _ ih => exact Conv.abs_cong L t t' ih
  | appL h hu ih => exact Conv.appL ih hu
  | appR ht _ ih => exact Conv.appR ht ih

/-! ## UN up to a maximum size -/

/-- Uniqueness for normal forms each of size at most `n`. -/
def UNUpTo (n : ℕ) : Prop :=
  ∀ p q : PreTerm, sz p ≤ n → sz q ≤ n → lc p → lc q → NF p → NF q → Conv p q → p = q

/-- Under `UNUpTo n`, `≈′` removes no free variable from a normal form of size at most `n`: if
`a ≈′ b` and `z ∉ fv b`, then `z ∉ fv a`. -/
lemma approxS_noFV {n : ℕ} (ih : UNUpTo n) {a b : PreTerm} (h : ApproxS a b) :
    ∀ z, lc a → NF a → sz a ≤ n → z ∉ fv b → z ∉ fv a := by
  induction h with
  | refl => exact fun _ _ _ _ h => h
  | app _ _ ih1 ih2 =>
    intro z hl hn hs hz
    cases hl with
    | app l1 l2 =>
    have nn := NF.app_inv (.app l1 l2) hn
    have := sz_pos ‹PreTerm›
    simp only [fv, Finset.mem_union, not_or, sz] at hz hs ⊢
    have := sz_pos ‹PreTerm›
    exact ⟨ih1 z l1 nn.1 (by omega) hz.1, ih2 z l2 nn.2 (by omega) hz.2⟩
  | @appC t t' u u' _ _ hu hu' hc ih1 =>
    intro z hl hn hs hz
    cases hl with
    | app l1 l2 =>
    have nn := NF.app_inv (.app l1 l2) hn
    have := sz_pos t; have := sz_pos u
    simp only [fv, Finset.mem_union, not_or, sz] at hz hs ⊢
    refine ⟨ih1 z l1 nn.1 (by omega) hz.1, fun hzu => ?_⟩
    obtain ⟨w, hw⟩ := exists_notMem_finset (fv u ∪ {z})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hw
    have hc' : Conv (substVar z (.fvar w) u) u' := by
      have := Conv.substVar_of_lc z (.fvar w) hc
      rwa [substVar_notMem_fv hz.2] at this
    have e := ih u (substVar z (.fvar w) u) (by omega)
      (by rw [sz_substVar_fvar]; omega) hu (substVar_lc z (.fvar w) hu) nn.2
      (NF.rename nn.2 z hw.1) (hc.trans hc'.symm)
    exact notMem_substVar (Ne.symm hw.2) u (e ▸ hzu)
  | abs L t t' _ ihb =>
    intro z hl hn hs hz
    cases hl with
    | abs L' _ hb =>
    obtain ⟨x, hx⟩ := exists_notMem_finset (L ∪ L' ∪ fv t ∪ {z})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    simp only [fv] at hz ⊢
    have hsz : sz (t ^ PreTerm.fvar x) = sz t := sz_openRec_fvar x t 0
    have hz' : z ∉ fv (t' ^ PreTerm.fvar x) := fun h => by
      rcases Finset.mem_union.mp (fv_openRec_sub x t' 0 h) with h | h
      · exact hz h
      · exact hx.2 (Finset.mem_singleton.mp h).symm
    have := ihb x hx.1.1.1 z (hb x hx.1.1.2) (NF.abs_openTerm_fvar hn hx.1.2)
      (by simp only [sz] at hs; omega) hz'
    exact fun h => this (fv_sub_openRec _ t 0 h)

lemma not_pair_of_nf_F {x : PreTerm} (hx : lc x) (hn : NF (.app .F x)) : ¬ IsPair x := by
  rintro ⟨a, b, rfl⟩
  cases hx with
  | app hDa hb =>
  cases hDa with
  | app _ ha => exact hn ⟨a, .fst ha hb⟩

lemma not_pair_of_nf_S {x : PreTerm} (hx : lc x) (hn : NF (.app .S x)) : ¬ IsPair x := by
  rintro ⟨a, b, rfl⟩
  cases hx with
  | app hDa hb =>
  cases hDa with
  | app _ ha => exact hn ⟨b, .snd ha hb⟩

/-- Under `UNUpTo n`, a locally closed normal form `λ t` with `sz (λ t) ≤ n + 1` is not an
`η`-redex up to `≈′`. -/
lemma not_etaA_of_nf {n : ℕ} (ih : UNUpTo n) (L : Finset ℕ) {t t' : PreTerm} (hl : lc (.abs t))
    (hA : ∀ z ∉ L, ApproxS (t ^ PreTerm.fvar z) (.app t' (.fvar z))) (hn : NF (.abs t))
    (hs : sz (.abs t) ≤ n + 1) : False := by
  fresh z ∉ L ∪ fv t ∪ fv t' with ⟨hz1, hz2, hz3⟩
  have hlz : lc (t ^ PreTerm.fvar z) := openTerm_lc_body hl (.fvar z)
  have hnz : NF (t ^ PreTerm.fvar z) := NF.abs_openTerm_fvar hn hz2
  have hsz : sz (t ^ PreTerm.fvar z) = sz t := sz_openRec_fvar z t 0
  simp only [sz] at hs
  -- `t ^ z = a z` with `a ≈′ t'` and `a` normal
  have key : ∃ a, t ^ PreTerm.fvar z = .app a (.fvar z) ∧ ApproxS a t' := by
    have h := hA z hz1
    generalize e : t ^ PreTerm.fvar z = s at h hlz hnz hsz
    cases h with
    | refl => exact ⟨t', rfl, .refl _⟩
    | app h1 h2 => exact ⟨_, by rw [h2.fvar_right], h1⟩
    | appC h1 _ hb _ hc =>
      cases hlz with
      | app la lb =>
      have nn := NF.app_inv (.app la lb) hnz
      have := sz_pos ‹PreTerm›
      have hb' : _ = PreTerm.fvar z := ih _ _ (by simp only [sz] at hsz; omega)
        (by simp [sz]; omega) hb (.fvar z) nn.2
        (fun ⟨_, r⟩ => by cases r) hc
      exact ⟨_, by rw [hb'], h1⟩
  obtain ⟨a, ea, ha⟩ := key
  rw [ea] at hlz hnz hsz
  cases hlz with
  | app la _ =>
  have nn := NF.app_inv (.app la (.fvar z)) hnz
  simp only [sz] at hsz
  have hza : z ∉ fv a := approxS_noFV ih ha z la nn.1 (by omega) hz3
  have et : t = .app a (.bvar 0) := by
    have e' := congrArg (closeRec 0 z) ea
    change closeRec 0 z (openRec 0 (.fvar z) t) = _ at e'
    rw [closeRec_openRec_same z t 0 hz2] at e'
    simpa [closeRec, closeRec_notMem z a 0 hza] using e'
  subst et
  exact hn ⟨a, .eta la⟩

/-- Under `UNUpTo n`, a locally closed normal form `t` with `sz t ≤ n + 1` has no `RedLR` step. -/
lemma not_redLR_of_nf {n : ℕ} (ih : UNUpTo n) {t : PreTerm} (hl : lc t) (hn : NF t)
    (hs : sz t ≤ n + 1) {t' : PreTerm} : ¬ RedLR t t' := by
  intro h
  revert hl hn hs
  induction h with
  | beta h1 h2 => exact fun _ hn _ => hn ⟨_, .beta h1 h2⟩
  | fst h1 h2 => exact fun _ hn _ => hn ⟨_, .fst h1 h2⟩
  | snd h1 h2 => exact fun _ hn _ => hn ⟨_, .snd h1 h2⟩
  | etaA L hl _ hA => exact fun _ hn hs => not_etaA_of_nf ih L hl hA hn hs
  | @spl x y hx hy hc =>
    intro hl hn hs
    have h1 := NF.app_inv hl hn
    have hFx : NF (.app .F x) := (NF.app_inv (.app .D (.app .F hx)) h1.1).2
    have hnx : NF x := (NF.app_inv (.app .F hx) hFx).2
    have hSx : NF (.app .S x) :=
      normal_proj_of_nonPair hnx (not_pair_of_nf_F hx hFx) .S (.inr rfl)
    have := sz_pos x; have := sz_pos y
    have e : .app .S x = y :=
      ih _ _ (by simp only [sz] at hs ⊢; omega) (by simp only [sz] at hs; omega)
        (.app .S hx) hy hSx h1.2 hc
    subst e
    exact hn ⟨x, .sp hx⟩
  | @spr x y hx hy hc =>
    intro hl hn hs
    have h1 := NF.app_inv hl hn
    have hy' : NF y := (NF.app_inv (.app .D hy) h1.1).2
    have hSx : NF (.app .S x) := h1.2
    have hnx : NF x := (NF.app_inv (.app .S hx) hSx).2
    have hFx : NF (.app .F x) :=
      normal_proj_of_nonPair hnx (not_pair_of_nf_S hx hSx) .F (.inl rfl)
    have := sz_pos x; have := sz_pos y
    have e : .app .F x = y :=
      ih _ _ (by simp only [sz] at hs ⊢; omega) (by simp only [sz] at hs; omega)
        (.app .F hx) hy hFx hy' hc
    subst e
    exact hn ⟨x, .sp hx⟩
  | abs L t t' _ ihb =>
    intro hl hn hs
    fresh x ∉ L ∪ fv t with ⟨hx1, hx2⟩
    have hsz : sz (t ^ PreTerm.fvar x) = sz t := sz_openRec_fvar x t 0
    exact ihb x hx1 (openTerm_lc_body hl (.fvar x)) (NF.abs_openTerm_fvar hn hx2)
      (by simp only [sz] at hs; omega)
  | appL _ _ ihb =>
    intro hl hn hs
    cases hl with
    | app h1 h2 =>
      exact ihb h1 (NF.app_inv (.app h1 h2) hn).1 (by
        have := sz_pos ‹PreTerm›; simp only [sz] at hs; omega)
  | appR _ _ ihb =>
    intro hl hn hs
    cases hl with
    | app h1 h2 =>
      exact ihb h2 (NF.app_inv (.app h1 h2) hn).2 (by
        have := sz_pos ‹PreTerm›; simp only [sz] at hs; omega)

/-! ## Normal forms related by `≈′` are equal -/

/-- Under `UNUpTo n`, two locally closed normal forms of size at most `n + 1` related by `≈′` are
equal. -/
lemma approxS_nf_eq {n : ℕ} (ih : UNUpTo n) {p q : PreTerm} (hsp : sz p ≤ n + 1)
    (hsq : sz q ≤ n + 1) (hp : lc p) (hq : lc q) (hnp : NF p) (hnq : NF q) (h : ApproxS p q) :
    p = q := by
  revert hsp hsq
  revert hp hq hnp hnq
  induction h with
  | refl => exact fun _ _ _ _ _ _ => rfl
  | app _ _ ih1 ih2 =>
    intro hp hq hnp hnq hs hs'
    cases hp with
    | app l1 l2 =>
    cases hq with
    | app l1' l2' =>
    have n1 := NF.app_inv (.app l1 l2) hnp
    have n2 := NF.app_inv (.app l1' l2') hnq
    simp only [sz] at hs hs'
    have := sz_pos ‹PreTerm›
    rw [ih1 l1 l1' n1.1 n2.1 (by omega) (by omega), ih2 l2 l2' n1.2 n2.2 (by omega) (by omega)]
  | @appC t t' u u' _ _ hu hu' hc ih1 =>
    intro hp hq hnp hnq hs hs'
    cases hp with
    | app l1 l2 =>
    cases hq with
    | app l1' l2' =>
    have n1 := NF.app_inv (.app l1 l2) hnp
    have n2 := NF.app_inv (.app l1' l2') hnq
    have := sz_pos t; have := sz_pos t'; have := sz_pos u; have := sz_pos u'
    simp only [sz] at hs hs'
    rw [ih1 l1 l1' n1.1 n2.1 (by omega) (by omega),
      ih u u' (by omega) (by omega) hu hu' n1.2 n2.2 hc]
  | abs L t t' _ ihb =>
    intro hp hq hnp hnq hs hs'
    fresh x ∉ L ∪ fv t ∪ fv t' with ⟨hx1, hx2, hx3⟩
    have e1 : sz (t ^ PreTerm.fvar x) = sz t := sz_openRec_fvar x t 0
    have e2 : sz (t' ^ PreTerm.fvar x) = sz t' := sz_openRec_fvar x t' 0
    simp only [sz] at hs hs'
    have e := ihb x hx1 (openTerm_lc_body hp (.fvar x)) (openTerm_lc_body hq (.fvar x))
      (NF.abs_openTerm_fvar hnp hx2) (NF.abs_openTerm_fvar hnq hx3) (by omega) (by omega)
    have e' := congrArg (closeRec 0 x) e
    change closeRec 0 x (openRec 0 (.fvar x) t) = closeRec 0 x (openRec 0 (.fvar x) t') at e'
    rw [closeRec_openRec_same x t 0 hx2, closeRec_openRec_same x t' 0 hx3] at e'
    rw [e']

end LRSystem

end SPEta
