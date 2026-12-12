import SPEta.RProjection.EtaCases
import SPEta.Labelled.AsInterface

/-!
# Reading back: admissible and frozen terms

Write `ψ` for `erase`. Fix `UNUpTo n`. A term `t` is *rigid* (`Rigid t`) if `ψ a = ψ b`
syntactically for every pair `[a,b]_α` in `t`, at every position, `T` included. It is
*admissible* (`Admissible n t`) if it is `Coherent` and rigid and `ψ t` is normal with
`sz (ψ t) ≤ n + 1`. It is *frozen at `p`* (`Frozen p t`) if it is `Coherent` and rigid and
`ψ t = p`.

## Main results

* `not_admissible_of_rStep`: no `RedRule` step fires from an admissible term. At the root it is
  one `RedLR` step on `ψ` (`erase_rroot`), which `LRSystem.not_redLR_of_nf` excludes on a normal
  term; inside a second component, `Rigid` gives the same `ψ`.
* `etaN_redLR`: a labelled `EtaN` step is one `RedLR.etaA` step on `ψ`, so no `EtaN` step fires
  from an admissible term.
* `normStep_rigid`, `dupStep_rigid`: `Cancel`, `AppDist`, `AbsDist` and `DupStep` steps from an
  admissible term keep `Rigid` and `ψ` (a `Cancel` step to the second component keeps `ψ`
  because of `Rigid`).
* `start_frozen`: the start of a normal form `p` is frozen at `p`.

`ReadBack.OverDD` carries this along `DupDev`.
-/

namespace SPEta

open PreTerm (openTerm fv sz)

set_option autoImplicit false

namespace ReadBack

open LabTerm LTerm LabSys LRSystem Relation

/-- Rigid pairs: `ψ` of the two components of every pair are equal. -/
def Rigid : LTerm → Prop
  | .abs t => Rigid t
  | .app t u => Rigid t ∧ Rigid u
  | .pair _ a b => erase a = erase b ∧ Rigid a ∧ Rigid b
  | .bvar _ | .fvar _ | .D | .F | .S => True

lemma Rigid.openRec (x : ℕ) : ∀ (t : LTerm) (k : ℕ), Rigid t →
    Rigid (LTerm.openRec k (.fvar x) t)
  | .bvar i, k, _ => by unfold LTerm.openRec; split_ifs <;> trivial
  | .fvar _, _, _ | .D, _, _ | .F, _, _ | .S, _, _ => trivial
  | .abs t, k, h => Rigid.openRec x t (k + 1) h
  | .app t u, k, h => ⟨Rigid.openRec x t k h.1, Rigid.openRec x u k h.2⟩
  | .pair _ a b, k, h => by
    refine ⟨?_, Rigid.openRec x a k h.2.1, Rigid.openRec x b k h.2.2⟩
    rw [erase_openRec, erase_openRec, h.1]

lemma Rigid.of_openRec {x : ℕ} : ∀ (t : LTerm) (k : ℕ), x ∉ LTerm.fv t →
    Rigid (LTerm.openRec k (.fvar x) t) → Rigid t
  | .bvar _, _, _, _ | .fvar _, _, _, _ | .D, _, _, _ | .F, _, _, _ | .S, _, _, _ => trivial
  | .abs t, k, hx, h => Rigid.of_openRec t (k + 1) hx h
  | .app t u, k, hx, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at hx
    exact ⟨Rigid.of_openRec t k hx.1 h.1, Rigid.of_openRec u k hx.2 h.2⟩
  | .pair _ a b, k, hx, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at hx
    refine ⟨?_, Rigid.of_openRec a k hx.1 h.2.1, Rigid.of_openRec b k hx.2 h.2.2⟩
    have e := h.1
    rw [erase_openRec, erase_openRec] at e
    exact openRec_fvar_inj (RProjection.fv_erase hx.1) (RProjection.fv_erase hx.2) e

lemma rigid_embed : ∀ M : PreTerm, Rigid (embed M)
  | .bvar _ | .fvar _ | .D | .F | .S => trivial
  | .abs t => rigid_embed t
  | .app t u => ⟨rigid_embed t, rigid_embed u⟩

/-! ## `EtaN` is `RedLR.etaA` on `ψ` -/

lemma xTree_conv {x : ℕ} {ℓ : Lab} {P : LTerm} (h : XTree x ℓ P) :
    P.lc ∧ Conv (erase P) (.fvar x) := by
  induction h with
  | var => exact ⟨.fvar x, .refl _⟩
  | tconv _ h1 h2 => exact ⟨h1, h2⟩
  | pair _ _ ih1 ih2 => exact ⟨.pair _ ih1.1 ih2.1, ih1.2⟩

/-- An `EtaN` step at a defined label is one `RedLR.etaA` step on `ψ` (same cofinite `L`). -/
theorem etaN_redLR {β : Lab} {t n : LTerm} (hβ : β ≠ .T) (h : EtaN β t n) (ht : t.lc) :
    RedLR (erase t) (erase n) := by
  cases h with
  | @mk L _ m₁ m₂ _ hn hL =>
  refine .etaA L (erase_lc ht) (erase_lc hn) (fun z hz => ?_)
  obtain ⟨-, hs, hx⟩ := hL z hz
  have e : erase (openTerm (.app m₁ m₂) (.fvar z)) = erase (.app m₁ m₂) ^ PreTerm.fvar z :=
    erase_openTerm _ _
  rw [← e]
  change ApproxS (.app (erase (openTerm m₁ (.fvar z))) (erase (openTerm m₂ (.fvar z)))) _
  have a1 := erase_sim hβ hs
  by_cases hT : argLab (openTerm m₁ (.fvar z)) β = .T
  · rw [hT] at hx
    obtain ⟨l, c⟩ := xTree_conv hx
    exact .appC a1 (inScope_of_argLab_T hβ hT) (erase_lc l) (.fvar z) c
  · rw [RProjection.erase_tree hx hT]
    exact .app a1 (.refl _)

/-! ## Admissible and frozen terms -/

/-- `t` is admissible: coherent, rigid, and `ψ t` is normal with `sz (ψ t) ≤ n + 1`. -/
abbrev Admissible (n : ℕ) (t : LTerm) : Prop :=
  Coherent t ∧ Rigid t ∧ NF (erase t) ∧ sz (erase t) ≤ n + 1

lemma admissible_abs {n : ℕ} {t : LTerm} (h : Admissible n (.abs t)) :
    ∃ L : Finset ℕ, ∀ x ∉ L, Admissible n (openTerm t (.fvar x)) := by
  obtain ⟨c, r, hn, hs⟩ := h
  obtain ⟨L, hL⟩ := c.abs_inv
  refine ⟨L ∪ fv (erase t), fun x hx => ?_⟩
  simp only [Finset.mem_union, not_or] at hx
  have e : erase (openTerm t (.fvar x)) = erase t ^ PreTerm.fvar x := erase_openTerm t (.fvar x)
  refine ⟨hL x hx.1, Rigid.openRec x t 0 r, ?_, ?_⟩
  · rw [e]; exact NF.abs_openTerm_fvar hn hx.2
  · rw [e, show erase t ^ PreTerm.fvar x = PreTerm.openRec 0 _ _ from rfl, sz_openRec_fvar]
    simp only [erase, sz] at hs; omega

lemma admissible_app {n : ℕ} {t u : LTerm} (h : Admissible n (.app t u)) :
    Admissible n t ∧ Admissible n u := by
  obtain ⟨c, r, hn, hs⟩ := h
  obtain ⟨c1, c2⟩ := Coherent.app_inv c
  have nn := NF.app_inv (erase_lc (Coherent.app c1 c2).lc) hn
  have := sz_pos (erase t); have := sz_pos (erase u)
  simp only [erase, sz] at hs
  exact ⟨⟨c1, r.1, nn.1, by omega⟩, ⟨c2, r.2, nn.2, by omega⟩⟩

lemma admissible_pair {n : ℕ} {α : List Bool} {a b : LTerm} (h : Admissible n (.pair α a b)) :
    Admissible n a ∧ Admissible n b := by
  obtain ⟨c, r, hn, hs⟩ := h
  obtain ⟨-, c1, c2⟩ := c.pair_inv
  exact ⟨⟨c1, r.2.1, hn, hs⟩, ⟨c2, r.2.2, r.1 ▸ hn, r.1 ▸ hs⟩⟩

/-- `t` is frozen at `p`: coherent, rigid, and `ψ t = p`. -/
abbrev Frozen (p : PreTerm) (t : LTerm) : Prop := Coherent t ∧ Rigid t ∧ erase t = p

variable {n : ℕ} (ih : UNUpTo n)
include ih

/-- **No `RedRule` step from an admissible term** (by `LRSystem.not_redLR_of_nf`). The proof does
not go through `erase_rStep`: inside a second component that lemma gives no step; `Rigid` makes
the component's `ψ` normal. -/
theorem not_admissible_of_rStep {β : Lab} {t t' : LTerm}
    (h : CStep RedRule β t t') : Admissible n t → False := by
  induction h with
  | root _ h =>
    rintro ⟨c, -, hn, hs⟩
    exact not_redLR_of_nf ih (erase_lc c.lc) hn hs (erase_rroot h c.lc)
  | abs L t t' _ ihs =>
    intro hp
    obtain ⟨L', hL'⟩ := admissible_abs hp
    fresh x ∉ L ∪ L' with ⟨hx1, hx2⟩
    exact ihs x hx1 (hL' x hx2)
  | appL _ ihs => exact fun hp => ihs (admissible_app hp).1
  | appR _ ihs => exact fun hp => ihs (admissible_app hp).2
  | pairL _ ihs => exact fun hp => ihs (admissible_pair hp).1
  | pairR _ ihs => exact fun hp => ihs (admissible_pair hp).2

omit ih in
/-- A rule that keeps `Rigid` and `ψ` at an admissible redex keeps them at any position: from an
admissible `t`, a step `t → t'` gives `Rigid t'` and `ψ t' = ψ t`. -/
theorem cStep_rigid {r : Lab → LTerm → LTerm → Prop}
    (hroot : ∀ β t t', β ≠ .T → r β t t' → Admissible n t → Rigid t' ∧ erase t' = erase t)
    {β : Lab} {t t' : LTerm} (h : CStep r β t t') :
    Admissible n t → Rigid t' ∧ erase t' = erase t := by
  induction h with
  | root hβ h => exact hroot _ _ _ hβ h
  | abs L t t' _ ihs =>
    intro hp
    obtain ⟨L', hL'⟩ := admissible_abs hp
    obtain ⟨x, hx⟩ := exists_notMem_finset
      (L ∪ L' ∪ fv (erase t) ∪ fv (erase t') ∪ LTerm.fv t')
    simp only [Finset.mem_union, not_or] at hx
    obtain ⟨r', e⟩ := ihs x hx.1.1.1.1 (hL' x hx.1.1.1.2)
    refine ⟨Rigid.of_openRec t' 0 hx.2 r', ?_⟩
    rw [erase_openTerm, erase_openTerm] at e
    simp only [erase]
    rw [openTerm_fvar_inj hx.1.2 hx.1.1.2 e]
  | appL _ ihs =>
    intro hp
    obtain ⟨r', e⟩ := ihs (admissible_app hp).1
    exact ⟨⟨r', hp.2.1.2⟩, by simp only [erase, e]⟩
  | appR _ ihs =>
    intro hp
    obtain ⟨r', e⟩ := ihs (admissible_app hp).2
    exact ⟨⟨hp.2.1.1, r'⟩, by simp only [erase, e]⟩
  | pairL _ ihs =>
    intro hp
    obtain ⟨r', e⟩ := ihs (admissible_pair hp).1
    exact ⟨⟨e.trans hp.2.1.1, r', hp.2.1.2.2⟩, e⟩
  | pairR _ ihs =>
    intro hp
    obtain ⟨r', e⟩ := ihs (admissible_pair hp).2
    exact ⟨⟨hp.2.1.1.trans e.symm, hp.2.1.2.1, r'⟩, rfl⟩

/-- A `NormRule` step from an admissible term keeps `Rigid` and `ψ`: `Cancel`, `AppDist` and
`AbsDist` keep them, and `EtaN` does not fire (`etaN_redLR`, `LRSystem.not_redLR_of_nf`). -/
theorem normStep_rigid {β : Lab} {t t' : LTerm} (h : CStep NormRule β t t') (hp : Admissible n t) :
    Rigid t' ∧ erase t' = erase t := by
  refine cStep_rigid (fun β t t' hβ h hp => ?_) h hp
  obtain ⟨c, r, hn, hs⟩ := hp
  rcases h with (h | h | h) | h
  · cases h with
    | mk i _ =>
      cases i
      · exact ⟨r.2.1, rfl⟩
      · exact ⟨r.2.2, r.1.symm⟩
  · cases h
    exact ⟨⟨by simp only [erase, r.1.1], ⟨r.1.2.1, r.2⟩, ⟨r.1.2.2, r.2⟩⟩, rfl⟩
  · cases h
    exact ⟨⟨by simp only [erase, r.1], r.2.1, r.2.2⟩, rfl⟩
  · exact (not_redLR_of_nf ih (erase_lc c.lc) hn hs (etaN_redLR hβ h c.lc)).elim

omit ih in
/-- A `DupStep` step from an admissible term keeps `Rigid` and `ψ`. -/
theorem dupStep_rigid {β : Lab} {t t' : LTerm} (h : CStep DupStep β t t') (hp : Admissible n t) :
    Rigid t' ∧ erase t' = erase t := by
  refine cStep_rigid (fun β t t' _ h hp => ?_) h hp
  cases h
  exact ⟨⟨rfl, hp.2.1, hp.2.1⟩, rfl⟩

lemma frozen_reflTransGen_normStep {p : PreTerm} (hn : NF p) (hs : sz p ≤ n + 1) {β : Lab}
    {a b : LTerm} (h : ReflTransGen (NormStepAt β) a b) (ha : Frozen p a) : Frozen p b := by
  induction h with
  | refl => exact ha
  | tail _ hs' ihs =>
    obtain ⟨c, r, e⟩ := ihs
    obtain ⟨r', e'⟩ := normStep_rigid ih hs' ⟨c, r, e ▸ hn, e ▸ hs⟩
    exact ⟨coherent_of_normStep hs' c, r', e'.trans e⟩

/-- The start of a normal form `p` is frozen at `p`. -/
theorem start_frozen {p : PreTerm} (hp : PreTerm.lc p) (hn : NF p) (hs : sz p ≤ n + 1) :
    Frozen p (start p) :=
  frozen_reflTransGen_normStep ih hn hs (start_reach p)
      ⟨LabSys.coherent_embed hp, rigid_embed p, erase_embed p⟩

end ReadBack

end SPEta
