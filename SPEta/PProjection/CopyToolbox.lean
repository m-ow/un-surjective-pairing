import SPEta.PProjection.ParentCopies
import SPEta.PProjection.RootHelpers

/-!
# `ParDup` (copies at the parent label): the structural toolbox

Structural lemmas of `PProjection.ParDup` (a parallel `DupStep` at block roots), and the helpers
that move `NormStepAt` chains between labels and across `Sim`. In formulas, `~` is `Sim ℓ` and
`↠` is `ReflTransGen (NormStepAt ℓ)` at the label at hand.

* in `parDup_mono` the copies of a doubling are already at `fin α`, so they are raised directly;
* `abs_absorb` and `app_absorb` carry two labels: `ℓ` for the `ParDup` step and `ℓs ≥ ℓ` for the
  doubled side (`Sim` and `NormStepAt`). The copies are at `fin α`, while the components of the
  doubled side are at `fin α0`, `fin α1`;
* `parDup_split` splits off one doubling. At a doubled root the copies go up from `fin α` to
  `fin αi` (`parDup_mono`), so the target changes: `N ↠ N₁ ~ N₂`.

Helpers:

* `not_step_sim`: no `NormStepAt` step between `Sim`-related terms;
* `sim_reflTransGen`, `transGen_extend` (lifting of `NormStepAt` chains is
  `RProjection.reflTransGen_normStep_mono`);
* `coherent_parDup`, `parDup_T` (no doubling at `T`), `parDup_sim` (transport along `Sim`);
* `exists_cancelFirst` and `pair_index` (taking a `Cancel` redex first).
-/

namespace SPEta

open PreTerm (openTerm fv)

set_option autoImplicit false

namespace PProjection

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

/-! ## Coherence and `erase` -/

theorem coherent_parDup : ∀ {β : Lab} {b : Bool} {k : ℕ} {M N : LTerm}, ParDup β b k M N →
    Coherent M → Coherent N ∧ erase M = erase N := by
  intro β b k M N h
  induction h with
  | refl => intro c; exact ⟨c, rfl⟩
  | dbl _ _ _ ih0 ih1 =>
    intro c
    obtain ⟨c0, e0⟩ := ih0 c
    obtain ⟨c1, e1⟩ := ih1 c
    exact ⟨.pair (by rw [← e0, ← e1]; exact .refl _) c0 c1, by simp [erase, e0]⟩
  | @abs β b k t t' L _ ih =>
    intro c
    obtain ⟨L', hL'⟩ := c.abs_inv
    have key : ∀ x ∉ L ∪ L', Coherent (openTerm t' (.fvar x)) ∧
        erase (openTerm t (.fvar x)) = erase (openTerm t' (.fvar x)) := fun x hx => by
      simp only [Finset.mem_union, not_or] at hx
      exact ih x hx.1 (hL' x hx.2)
    refine ⟨.abs (L ∪ L') _ (fun x hx => (key x hx).1), ?_⟩
    fresh x ∉ L ∪ L' ∪ fv (erase t) ∪ fv (erase t') with ⟨hx1, hx2, hx3, hx4⟩
    have := (key x (by simp [hx1, hx2])).2
    rw [erase_openTerm, erase_openTerm] at this
    simp only [erase]
    congr 1
    exact openTerm_fvar_inj hx3 hx4 this
  | app _ _ ih1 ih2 =>
    intro c
    obtain ⟨c1, c2⟩ := Coherent.app_inv c
    obtain ⟨d1, e1⟩ := ih1 c1
    obtain ⟨d2, e2⟩ := ih2 c2
    exact ⟨.app d1 d2, by simp [erase, e1, e2]⟩
  | pair _ _ ih1 ih2 =>
    intro c
    obtain ⟨h, c1, c2⟩ := c.pair_inv
    obtain ⟨d1, e1⟩ := ih1 c1
    obtain ⟨d2, e2⟩ := ih2 c2
    exact ⟨.pair (by rw [← e1, ← e2]; exact h) d1 d2, by simp [erase, e1]⟩

lemma erase_parDup {β : Lab} {b : Bool} {k : ℕ} {M N : LTerm} (h : ParDup β b k M N)
    (cM : Coherent M) :
    erase M = erase N := (coherent_parDup h cM).2

/-! ## `NormStepAt` chains between labels and across `Sim` -/

/-- A component of `[.,.]_α` sits above `α`, whatever the context. -/
lemma fin_le_compLab {ℓ : Lab} (hℓ : ℓ ≠ .T) (α : List Bool) (i : Bool) :
    LabLe (.fin α) (compLab α i ℓ) := by
  rw [compLab_of hℓ]; exact labLe_fin (List.prefix_append _ _)

lemma cStep_of_cancel {ℓ : Lab} {a b : LTerm} (h : CancelAt ℓ a b) : NormStepAt ℓ a b :=
  RProjection.cStep_map (fun _ _ _ r => .inl (.inl r)) h

lemma cancel_rn (z y : ℕ) {β : Lab} {t t' : LTerm} (h : Cancel β t t') :
    Cancel β (rn z y t) (rn z y t') := by
  cases h with
  | mk i hp => cases i <;> exact .mk _ hp

/-- No `NormStepAt` step between `Sim`-related terms: `normWeight` strictly decreases along a step
and is invariant under `Sim`. -/
lemma not_step_sim {ℓ : Lab} {a b : LTerm} (h : NormStepAt ℓ a b) (s : Sim ℓ a b) : False := by
  have h1 := normWeight_lt_of_normStep h
  rw [normWeight_eq_of_sim s] at h1
  exact lt_irrefl _ h1

/-- Transport of a `NormStepAt` chain across `Sim`. -/
lemma sim_reflTransGen {ℓ : Lab} {a a' b : LTerm} (s : Sim ℓ a a')
    (h : ReflTransGen (NormStepAt ℓ) a b) :
    ∃ b', ReflTransGen (NormStepAt ℓ) a' b' ∧ Sim ℓ b b' :=
  Rewriting.exists_reflTransGen_modulo (fun a a' b => simNormComm ℓ a a' b) s h

/-- A `TransGen` chain at `ℓ'`, then `Sim ℓ'`, then a chain at `ℓ ≤ ℓ'`: a `TransGen` chain at
`ℓ'`, up to `Sim ℓ'`. -/
lemma transGen_extend {ℓ ℓ' : Lab} {N A B C : LTerm} (tg : TransGen (NormStepAt ℓ') N A)
    (s : Sim ℓ' A B) (cB : Coherent B) (n : ReflTransGen (NormStepAt ℓ) B C) (hle : LabLe ℓ ℓ') :
    ∃ X, TransGen (NormStepAt ℓ') N X ∧ Sim ℓ' X C := by
  obtain ⟨c, hc, sc⟩ := reflTransGen_normStep_mono n cB hle
  obtain ⟨d, hd, sd⟩ := sim_reflTransGen ((Sim.equivalence _).symm s) hc
  exact ⟨d, tg.trans_left hd, (Sim.equivalence _).trans ((Sim.equivalence _).symm sd) sc⟩

/-- The clause of `HalfProj` when the doubled side starts with a root rule. -/
lemma clause_of_root {β : Lab} {N N₁ N' : LTerm} (r : NormRule β N N₁)
    (n : ReflTransGen (NormStepAt β) N₁ N') (cN₁ : Coherent N₁) :
    ∀ ℓ', LabLe β ℓ' → ∀ {M P : LTerm}, NormStepAt ℓ' M P →
      ∃ N'', TransGen (NormStepAt ℓ') N N'' ∧ Sim ℓ' N'' N' := by
  intro ℓ' hle M P hst
  have hT := CStep.ne_T hst
  obtain ⟨c, hc, sc⟩ := reflTransGen_normStep_mono n cN₁ hle
  exact ⟨c, TransGen.head' (.root hT (NormRule.mono r hle hT)) hc, sc⟩

/-- **Case `refl`**: no doubling. -/
lemma halfProj_refl {β : Lab} {M P : LTerm} (hs : NormStepAt β M P) : HalfProj β M P M :=
  ⟨P, P, 0, .refl P, .single hs, .inl rfl,
    fun _ _ hst => ⟨P, .single hst, .inl rfl⟩⟩

/-! ## `ParDup` goes up in label -/

theorem parDup_mono : ∀ {ℓ : Lab} {b : Bool} {k : ℕ} {u u' : LTerm}, ParDup ℓ b k u u' →
    Coherent u → ∀ {ℓ' : Lab}, LabLe ℓ ℓ' →
      ∃ u'' u''' k'', k'' ≤ k ∧ ParDup ℓ' b k'' u u'' ∧ ReflTransGen (NormStepAt ℓ') u' u''' ∧
        Sim ℓ' u''' u'' := by
  have tcase : ∀ {ℓ : Lab} {b : Bool} {k : ℕ} {u u' : LTerm}, ParDup ℓ b k u u' → Coherent u →
      ∃ u'' u''' k'', k'' ≤ k ∧ ParDup .T b k'' u u'' ∧ ReflTransGen (NormStepAt .T) u' u''' ∧
        Sim .T u''' u'' := fun h cu =>
    ⟨_, _, 0, Nat.zero_le _, .refl _, .refl,
      .inr (.tpos (coherent_parDup h cu).1 cu (by rw [erase_parDup h cu]; exact .refl _))⟩
  intro ℓ b k u u' h
  induction h with
  | refl t => intro _ ℓ' _; exact ⟨t, t, 0, le_rfl, .refl t, .refl, .inl rfl⟩
  | @dbl α k₀ k₁ t t₀ t₁ hn h0 h1 ih0 ih1 =>
    intro cu ℓ' hle
    by_cases hT : ℓ' = .T
    · subst hT; exact tcase (.dbl hn h0 h1) cu
    have hpre : Pre α ℓ' := PProjection.pre_of_le hle hT (List.prefix_refl α)
    by_cases hi : ∃ i, Pre (α ++ [i]) ℓ'
    · obtain ⟨i, hi⟩ := hi
      have hc := Cancel.mk (β := ℓ') (a₀ := t₀) (a₁ := t₁) i hi
      cases i
      · obtain ⟨u'', u''', k'', hk, p, n, s⟩ := ih0 cu hle
        exact ⟨u'', u''', k'', by omega, p,
          .head (.root hT (.inl (.inl (by simpa using hc)))) n, s⟩
      · obtain ⟨u'', u''', k'', hk, p, n, s⟩ := ih1 cu hle
        exact ⟨u'', u''', k'', by omega, p,
          .head (.root hT (.inl (.inl (by simpa using hc)))) n, s⟩
    · obtain rfl := pre_label hpre hi
      exact ⟨_, _, _, le_rfl, .dbl hn h0 h1, .refl, .inl rfl⟩
  | @abs ℓ b k t t' L hb ih =>
    intro cu ℓ' hle
    by_cases hT : ℓ' = .T
    · subst hT; exact tcase (.abs L hb) cu
    fresh z ∉ L ∪ LTerm.fv t ∪ LTerm.fv t' with ⟨zL, zt, zt'⟩
    have co : Coherent (openTerm t (.fvar z)) := coherent_openTerm cu (.fvar z)
    have cabs' : Coherent (.abs t') := (coherent_parDup (.abs L hb : ParDup ℓ b k _ _) cu).1
    have co' : Coherent (openTerm t' (.fvar z)) := coherent_openTerm cabs' (.fvar z)
    obtain ⟨v, w, k'', hk, hp, hn, s⟩ := ih z zL co hle
    have cv : Coherent v := (coherent_parDup hp co).1
    have cw : Coherent w := coherent_of_reflTransGen hn co'
    have pp := parDup_close (b := b) z co.lc cv.lc hp
    rw [closeRec_openTerm_fvar zt] at pp
    exact ⟨.abs (LabRename.closeRec 0 z v), .abs (LabRename.closeRec 0 z w), k'', hk, pp,
      reflTransGen_normStep_abs_close zt' co'.lc hn, .inr (simP_abs_close hT cw cv.lc s)⟩
  | @app ℓ b k₁ k₂ t t' s s' h1 h2 ih1 ih2 =>
    intro cu ℓ' hle
    by_cases hT : ℓ' = .T
    · subst hT; exact tcase (.app h1 h2) cu
    obtain ⟨ct, cs⟩ := Coherent.app_inv cu
    have ct' : Coherent t' := (coherent_parDup h1 ct).1
    have cs' : Coherent s' := (coherent_parDup h2 cs).1
    obtain ⟨t'', t''', k₁', hk₁, p1, n1, s1⟩ := ih1 ct hle
    have e1 : argLab t' ℓ = argLab t ℓ := argLab_parDup h1
    have e3 : argLab t'' ℓ' = argLab t ℓ' := argLab_parDup p1
    have e4 : argLab t''' ℓ' = argLab t'' ℓ' := by
      rcases s1 with e | e
      · rw [e]
      · exact e.argLab_eq hT _
    have hle2 : LabLe (argLab t' ℓ) (argLab t ℓ') := by rw [e1]; exact LabLe.argLab t hle
    obtain ⟨s'', s''', k₂', hk₂, p2, n2, s2⟩ := ih2 cs hle2
    have ct''' : Coherent t''' := coherent_of_reflTransGen n1 ct'
    have cs''' : Coherent s''' := coherent_of_reflTransGen n2 cs'
    refine ⟨.app t'' s'', .app t''' s''', k₁' + k₂', by omega, .app p1 (by rw [e3]; exact p2),
      ?_, .inr ?_⟩
    · exact (reflTransGen_map (fun w => .app w s') (fun _ _ h => .appL h) n1).trans
        (reflTransGen_map (fun w => .app t''' w) (fun _ _ h => .appR (by rw [e4, e3]; exact h)) n2)
    · exact .app hT (Sim.toSimP s1 ct''') (by rw [e4, e3]; exact Sim.toSimP s2 cs''')
  | @pair ℓ b α k₁ k₂ a a' c c' h1 h2 ih1 ih2 =>
    intro cu ℓ' hle
    by_cases hT : ℓ' = .T
    · subst hT; exact tcase (.pair h1 h2) cu
    obtain ⟨_, ca, cc⟩ := cu.pair_inv
    obtain ⟨a'', a''', k₁', hk₁, p1, n1, s1⟩ := ih1 ca (PProjection.compLab_le hle hT)
    obtain ⟨c'', c''', k₂', hk₂, p2, n2, s2⟩ := ih2 cc (PProjection.compLab_le hle hT)
    have pp : ParDup ℓ' b (k₁' + k₂') (.pair α a c) (.pair α a'' c'') := .pair p1 p2
    have cT := (coherent_parDup (.pair h1 h2 : ParDup ℓ b (k₁ + k₂) _ _) cu).1
    have nn : ReflTransGen (NormStepAt ℓ') (.pair α a' c') (.pair α a''' c''') :=
      (reflTransGen_map (fun w => .pair α w c') (fun _ _ h => .pairL h) n1).trans
        (reflTransGen_map (fun w => .pair α a''' w) (fun _ _ h => .pairR h) n2)
    have cN := coherent_of_reflTransGen nn cT
    obtain ⟨_, ca''', cc'''⟩ := cN.pair_inv
    refine ⟨.pair α a'' c'', .pair α a''' c''', k₁' + k₂', by omega, pp, nn, .inr ?_⟩
    exact simP_pair hT cN (coherent_parDup pp cu).1 (Sim.toSimP s1 ca''') (Sim.toSimP s2 cc''')

/-- At a `T` position there is no doubling: a `ParDup` step is the identity. -/
lemma parDup_T : ∀ {ℓ : Lab} {b : Bool} {k : ℕ} {s s' : LTerm}, ParDup ℓ b k s s' → ℓ = .T →
    s' = s ∧ k = 0 := by
  intro ℓ b k s s' h
  induction h with
  | refl => intro _; exact ⟨rfl, rfl⟩
  | dbl => intro h; cases h
  | @abs ℓ b k t t' L _ ih =>
    intro hT
    fresh z ∉ L ∪ LTerm.fv t ∪ LTerm.fv t' with ⟨hz1, hz2, hz3⟩
    obtain ⟨e, hk⟩ := ih z hz1 hT
    have e' := congrArg (LabRename.closeRec 0 z) e
    rw [closeRec_openTerm_fvar hz3, closeRec_openTerm_fvar hz2] at e'
    exact ⟨by rw [e'], hk⟩
  | @app ℓ b k₁ k₂ t t' u u' _ _ ih1 ih2 =>
    intro hT
    subst hT
    obtain ⟨e1, k1⟩ := ih1 rfl
    obtain ⟨e2, k2⟩ := ih2 (argLab_T t')
    exact ⟨by rw [e1, e2], by omega⟩
  | pair _ _ ih1 ih2 =>
    intro hT
    subst hT
    obtain ⟨e1, k1⟩ := ih1 (by simp [compLab])
    obtain ⟨e2, k2⟩ := ih2 (by simp [compLab])
    exact ⟨by rw [e1, e2], by omega⟩

/-! ## Splitting off one doubling -/

/-- A `ParDup` step on an application with `j + 1` doublings splits off one doubling, if the
steps on the function and the argument do. -/
lemma parDup_split_app {β : Lab} {b : Bool} {k₁ k₂ : ℕ} {t t' u u' : LTerm}
    (h1 : ParDup β false k₁ t t') (h2 : ParDup (argLab t' β) true k₂ u u')
    (ih1 : Coherent t → ∀ {j : ℕ}, k₁ = j + 1 → ∃ M₁ N₁ N₂ j', j' ≤ j ∧ CStep DupStep β t M₁ ∧
      ParDup β false 1 t M₁ ∧ ReflTransGen (NormStepAt β) t' N₁ ∧ Sim β N₁ N₂ ∧
      ParDup β false j' M₁ N₂)
    (ih2 : Coherent u → ∀ {j : ℕ}, k₂ = j + 1 → ∃ M₁ N₁ N₂ j', j' ≤ j ∧
      CStep DupStep (argLab t' β) u M₁ ∧ ParDup (argLab t' β) true 1 u M₁ ∧
      ReflTransGen (NormStepAt (argLab t' β)) u' N₁ ∧ Sim (argLab t' β) N₁ N₂ ∧
      ParDup (argLab t' β) true j' M₁ N₂) :
    Coherent (.app t u) → ∀ {j : ℕ}, k₁ + k₂ = j + 1 → ∃ M₁ N₁ N₂ j', j' ≤ j ∧
      CStep DupStep β (.app t u) M₁ ∧ ParDup β b 1 (.app t u) M₁ ∧
      ReflTransGen (NormStepAt β) (.app t' u') N₁ ∧ Sim β N₁ N₂ ∧ ParDup β b j' M₁ N₂ := by
  intro cM j hj
  obtain ⟨ct, cu⟩ := Coherent.app_inv cM
  rcases Nat.eq_zero_or_pos k₂ with e | e
  · subst e
    obtain rfl := parDup_zero h2 rfl
    obtain ⟨t₁, n₁, n₂, j', hj', hs, q1, hn, s, hp⟩ := ih1 ct (j := j) (by omega)
    have cn₁ : Coherent n₁ := coherent_of_reflTransGen hn (coherent_parDup h1 ct).1
    refine ⟨.app t₁ u, .app n₁ u, .app n₂ u, j', hj', .appL hs,
      by simpa using ParDup.app (b := b) q1 (.refl u),
      reflTransGen_map (fun w => .app w u) (fun _ _ h => .appL h) hn, ?_, ?_⟩
    · rcases s with e | sp
      · exact .inl (by rw [e])
      · exact .inr (.app (LabLe.ne_T (LabLe.refl β) (CStep.ne_T hs))
          sp (SimP.refl cu _))
    · simpa using ParDup.app (b := b) hp (.refl u)
  · obtain ⟨u₁, n₁, n₂, j', hj', hs, q1, hn, s, hp⟩ := ih2 cu (j := k₂ - 1) (by omega)
    have e1 : argLab t' β = argLab t β := argLab_parDup h1
    rw [e1] at hn s hp hs q1
    refine ⟨.app t u₁, .app t' n₁, .app t' n₂, k₁ + j', by omega, .appR hs,
      by simpa using ParDup.app (b := b) (.refl t) q1,
      reflTransGen_map (fun w => .app t' w) (fun _ _ h => .appR (by rw [e1]; exact h)) hn, ?_,
      .app h1 (by rw [e1]; exact hp)⟩
    have hβ : β ≠ .T := by
      intro eT; subst eT; exact CStep.ne_T hs (argLab_T t)
    rcases s with e | sp
    · exact .inl (by rw [e])
    · exact .inr (.app hβ (SimP.refl (coherent_parDup h1 ct).1 _) (by rw [e1]; exact sp))

/-- A `ParDup` step on a pair with `j + 1` doublings splits off one doubling, if the steps on the
components do. -/
lemma parDup_split_pair {β : Lab} {b : Bool} {α : List Bool} {k₁ k₂ : ℕ} {a a' c c' : LTerm}
    (h1 : ParDup (compLab α false β) true k₁ a a') (h2 : ParDup (compLab α true β) true k₂ c c')
    (ih1 : Coherent a → ∀ {j : ℕ}, k₁ = j + 1 → ∃ M₁ N₁ N₂ j', j' ≤ j ∧
      CStep DupStep (compLab α false β) a M₁ ∧ ParDup (compLab α false β) true 1 a M₁ ∧
      ReflTransGen (NormStepAt (compLab α false β)) a' N₁ ∧ Sim (compLab α false β) N₁ N₂ ∧
      ParDup (compLab α false β) true j' M₁ N₂)
    (ih2 : Coherent c → ∀ {j : ℕ}, k₂ = j + 1 → ∃ M₁ N₁ N₂ j', j' ≤ j ∧
      CStep DupStep (compLab α true β) c M₁ ∧ ParDup (compLab α true β) true 1 c M₁ ∧
      ReflTransGen (NormStepAt (compLab α true β)) c' N₁ ∧ Sim (compLab α true β) N₁ N₂ ∧
      ParDup (compLab α true β) true j' M₁ N₂) :
    Coherent (.pair α a c) → ∀ {j : ℕ}, k₁ + k₂ = j + 1 → ∃ M₁ N₁ N₂ j', j' ≤ j ∧
      CStep DupStep β (.pair α a c) M₁ ∧ ParDup β b 1 (.pair α a c) M₁ ∧
      ReflTransGen (NormStepAt β) (.pair α a' c') N₁ ∧ Sim β N₁ N₂ ∧ ParDup β b j' M₁ N₂ := by
  intro cM j hj
  obtain ⟨_, ca, cc⟩ := cM.pair_inv
  have cN := (coherent_parDup (.pair h1 h2 : ParDup β b (k₁ + k₂) _ _) cM).1
  obtain ⟨_, ca', cc'⟩ := cN.pair_inv
  rcases Nat.eq_zero_or_pos k₁ with e | e
  · subst e
    obtain rfl := parDup_zero h1 rfl
    obtain ⟨b₁, n₁, n₂, j', hj', hs, q1, hn, s, hp⟩ := ih2 cc (j := j) (by omega)
    have hβ : β ≠ .T := by
      intro eT; subst eT; exact CStep.ne_T hs (by simp [compLab])
    have nn := reflTransGen_map (S := NormStepAt _) (fun w => .pair α a w)
                                                                (fun _ _ h => .pairR h) hn
    have cN₁ := coherent_of_reflTransGen nn cN
    have pp : ParDup β b (0 + j') (.pair α a b₁) (.pair α a n₂) := .pair (.refl a) hp
    have cM₁ : Coherent (.pair α a b₁) := coherent_dupStep (.pairR hs) cM
    have cN₂ := (coherent_parDup pp cM₁).1
    obtain ⟨_, -, cn₁⟩ := cN₁.pair_inv
    refine ⟨.pair α a b₁, .pair α a n₁, .pair α a n₂, 0 + j', by omega, .pairR hs,
      by simpa using ParDup.pair (b := b) (.refl a) q1, nn,
      .inr (simP_pair hβ cN₁ cN₂ (SimP.refl ca _) (Sim.toSimP s cn₁)), pp⟩
  · obtain ⟨a₁, n₁, n₂, j', hj', hs, q1, hn, s, hp⟩ := ih1 ca (j := k₁ - 1) (by omega)
    have hβ : β ≠ .T := by
      intro eT; subst eT; exact CStep.ne_T hs (by simp [compLab])
    have nn := reflTransGen_map (S := NormStepAt _) (fun w => .pair α w c')
        (fun _ _ h => .pairL h) hn
    have cN₁ := coherent_of_reflTransGen nn cN
    have pp : ParDup β b (j' + k₂) (.pair α a₁ c) (.pair α n₂ c') := .pair hp h2
    have cM₁ : Coherent (.pair α a₁ c) := coherent_dupStep (.pairL hs) cM
    have cN₂ := (coherent_parDup pp cM₁).1
    obtain ⟨_, cn₁, -⟩ := cN₁.pair_inv
    refine ⟨.pair α a₁ c, .pair α n₁ c', .pair α n₂ c', j' + k₂, by omega, .pairL hs,
      by simpa using ParDup.pair (b := b) q1 (.refl c), nn,
      .inr (simP_pair hβ cN₁ cN₂ (Sim.toSimP s cn₁) (SimP.refl cc' _)), pp⟩

/-- A `ParDup` step `M → N` with `j + 1` doublings splits into a `DupStep` step `M → M₁` (also a
one-doubling `ParDup` step) and a `ParDup` step `M₁ → N₂` with at most `j` doublings, where
`N ↠ N₁ ~ N₂`. -/
theorem parDup_split : ∀ {β : Lab} {b : Bool} {k : ℕ} {M N : LTerm}, ParDup β b k M N → Coherent M →
    ∀ {j : ℕ}, k = j + 1 → ∃ M₁ N₁ N₂ j', j' ≤ j ∧ CStep DupStep β M M₁ ∧ ParDup β b 1 M M₁ ∧
      ReflTransGen (NormStepAt β) N N₁ ∧ Sim β N₁ N₂ ∧ ParDup β b j' M₁ N₂ := by
  intro β b k M N h
  induction h with
  | refl => intro _ j h; cases h
  | @dbl α k₀ k₁ t t₀ t₁ hn h0 h1 =>
    intro cM j hj
    obtain rfl : j = k₀ + k₁ := by omega
    obtain ⟨u₀, u₀', j₀, hj₀, p0, n0, s0⟩ := parDup_mono h0 cM (fin_le_comp α false)
    obtain ⟨u₁, u₁', j₁, hj₁, p1, n1, s1⟩ := parDup_mono h1 cM (fin_le_comp α true)
    have cN := (coherent_parDup (.dbl hn h0 h1 : ParDup (.fin α) true (k₀ + k₁ + 1) t _) cM).1
    have nn := PProjection.reflTransGen_pairBoth (ℓ := .fin α) n0 n1
    have pp : ParDup (.fin α) true (j₀ + j₁) (.pair α t t) (.pair α u₀ u₁) := .pair p0 p1
    have cN₁ := coherent_of_reflTransGen nn cN
    have cN₂ := (coherent_parDup pp (.pair (.refl _) cM cM)).1
    obtain ⟨_, c0, c1⟩ := cN₁.pair_inv
    exact ⟨_, _, _, j₀ + j₁, by omega, .root (by simp) (.mk (List.prefix_refl α) hn),
      parDup_double hn, nn,
      .inr (simP_pair (by simp) cN₁ cN₂ (Sim.toSimP s0 c0) (Sim.toSimP s1 c1)), pp⟩
  | @abs β b k t t' L hb ih =>
    intro cM j hj
    by_cases hT : β = .T
    · subst hT
      obtain ⟨-, hk⟩ := parDup_T (.abs L hb : ParDup .T b k _ _) rfl
      omega
    fresh z ∉ L ∪ LTerm.fv t ∪ LTerm.fv t' with ⟨zL, zt, zt'⟩
    have co : Coherent (openTerm t (.fvar z)) := coherent_openTerm cM (.fvar z)
    have cabs' : Coherent (.abs t') := (coherent_parDup (.abs L hb : ParDup β b k _ _) cM).1
    have co' : Coherent (openTerm t' (.fvar z)) := coherent_openTerm cabs' (.fvar z)
    obtain ⟨m₁, n₁, n₂, j', hj', hs, q1, hn, s, hp⟩ := ih z zL co hj
    have hlc : m₁.lc := dupStep_lc hs co.lc
    have cn₁ : Coherent n₁ := coherent_of_reflTransGen hn co'
    have ln₂ : n₂.lc := parDup_lc hp hlc
    refine ⟨.abs (LabRename.closeRec 0 z m₁), .abs (LabRename.closeRec 0 z n₁),
      .abs (LabRename.closeRec 0 z n₂), j', hj',
      cStep_abs_close (fun z y _ _ _ h => dupStep_rn z y h) zt hlc hs, ?_,
      reflTransGen_normStep_abs_close zt' co'.lc hn, .inr (simP_abs_close hT cn₁ ln₂ s),
      parDup_close (b := b) z hlc ln₂ hp⟩
    have := parDup_close (b := b) z co.lc hlc q1
    rwa [closeRec_openTerm_fvar zt] at this
  | app h1 h2 ih1 ih2 => exact parDup_split_app h1 h2 ih1 ih2
  | pair h1 h2 ih1 ih2 => exact parDup_split_pair h1 h2 ih1 ih2
/-! ## Absorbing a doubling at the root of a `λ`-body or a head (two labels) -/

/-- **`AbsDist` absorbs a doubled `λ`-body.** The `ParDup` step is at `ℓ`, the doubled side at
`ℓs ≥ ℓ`. -/
theorem abs_absorb (z : ℕ) : ∀ {ℓ : Lab} {b : Bool} {k : ℕ} {v w : LTerm}, ParDup ℓ b k v w →
    v.lc → ∀ {ℓs : Lab}, LabLe ℓ ℓs → ℓs ≠ .T → Coherent (.abs (LabRename.closeRec 0 z v)) →
    ∀ {w'' : LTerm}, Sim ℓs w'' w → Coherent w'' → Coherent (.abs (LabRename.closeRec 0 z w'')) →
    ∃ W W' k', ReflTransGen (NormStepAt ℓs) (.abs (LabRename.closeRec 0 z w'')) W ∧
      ParDup ℓ true k' (.abs (LabRename.closeRec 0 z v)) W' ∧ Sim ℓs W W' := by
  have leaf : ∀ {ℓ : Lab} {k : ℕ} {v w : LTerm}, ParDup ℓ false k v w →
      v.lc → ∀ {ℓs : Lab}, LabLe ℓ ℓs → ℓs ≠ .T → Coherent (.abs (LabRename.closeRec 0 z v)) →
      ∀ {w'' : LTerm}, Sim ℓs w'' w → Coherent w'' → Coherent (.abs (LabRename.closeRec 0 z w'')) →
      ∃ W W' k', ReflTransGen (NormStepAt ℓs) (.abs (LabRename.closeRec 0 z w'')) W ∧
        ParDup ℓ true k' (.abs (LabRename.closeRec 0 z v)) W' ∧ Sim ℓs W W' :=
    fun h lv _ _ hℓ _ _ s cw _ =>
      ⟨_, _, _, .refl, parDup_close z lv (parDup_lc h lv) h,
        .inr (simP_abs_close hℓ cw (parDup_lc h lv) s)⟩
  intro ℓ b k v w h
  induction h with
  | refl t => exact leaf (.refl t)
  | abs L hb _ => exact leaf (.abs L hb)
  | app h1 h2 _ _ => exact leaf (.app h1 h2)
  | pair h1 h2 _ _ => exact leaf (.pair h1 h2)
  | @dbl α k₀ k₁ t t₀ t₁ hn h0 h1 ih0 ih1 =>
    intro lv ℓs hle hℓ cv w'' s cw cb
    obtain ⟨V₀, V₁, rfl, s0, s1⟩ := PProjection.sim_pairE hℓ s
    obtain ⟨_, cV₀, cV₁⟩ := cw.pair_inv
    have lb : NormStepAt ℓs (.abs (LabRename.closeRec 0 z (.pair α V₀ V₁)))
        (.pair α (.abs (LabRename.closeRec 0 z V₀)) (.abs (LabRename.closeRec 0 z V₁))) :=
      .root hℓ (.inl (.inr (.inr .mk)))
    have cP := coherent_of_normStep lb cb
    obtain ⟨_, cb₀, cb₁⟩ := cP.pair_inv
    obtain ⟨W₀, W₀', k₀', n0, p0, r0⟩ :=
      ih0 lv (fin_le_compLab hℓ α false) (compLab_ne_T_of_ne_T hℓ α false) cv s0 cV₀ cb₀
    obtain ⟨W₁, W₁', k₁', n1, p1, r1⟩ :=
      ih1 lv (fin_le_compLab hℓ α true) (compLab_ne_T_of_ne_T hℓ α true) cv s1 cV₁ cb₁
    have pp : ParDup (.fin α) true (k₀' + k₁' + 1) (.abs (LabRename.closeRec 0 z t))
        (.pair α W₀' W₁') := .dbl (fun _ _ _ e => by cases e) p0 p1
    have nn : ReflTransGen (NormStepAt ℓs) (.abs (LabRename.closeRec 0 z (.pair α V₀ V₁)))
        (.pair α W₀ W₁) := (ReflTransGen.single lb).trans (PProjection.reflTransGen_pairBoth n0 n1)
    have cW := coherent_of_reflTransGen nn cb
    have cW' := (coherent_parDup pp cv).1
    obtain ⟨_, cW₀, cW₁⟩ := cW.pair_inv
    exact ⟨_, _, _, nn, pp,
      .inr (simP_pair hℓ cW cW' (Sim.toSimP r0 cW₀) (Sim.toSimP r1 cW₁))⟩

/-- **`AppDist` absorbs a doubled head.** The `ParDup` step of the head is at `ℓ`, the doubled
side at `ℓs ≥ ℓ`; the `ParDup` step of the argument is at a label below `argLab t ℓ`. -/
theorem app_absorb : ∀ {ℓ : Lab} {b : Bool} {k₁ : ℕ} {t t' : LTerm}, ParDup ℓ b k₁ t t' →
    Coherent t → ∀ {ℓs : Lab}, LabLe ℓ ℓs → ℓs ≠ .T → ∀ {t'' : LTerm}, Sim ℓs t'' t' →
    Coherent t'' → ∀ {ℓa : Lab} {k₂ : ℕ} {u u' : LTerm}, ParDup ℓa true k₂ u u' → Coherent u →
      LabLe ℓa (argLab t ℓ) →
      ∃ W W' k', ReflTransGen (NormStepAt ℓs) (.app t'' u') W ∧ ParDup ℓ true k' (.app t u) W' ∧
        Sim ℓs W W' := by
  have leaf : ∀ {ℓ : Lab} {k₁ : ℕ} {t t' : LTerm}, ParDup ℓ false k₁ t t' →
      Coherent t → ∀ {ℓs : Lab}, LabLe ℓ ℓs → ℓs ≠ .T → ∀ {t'' : LTerm}, Sim ℓs t'' t' →
      Coherent t'' → ∀ {ℓa : Lab} {k₂ : ℕ} {u u' : LTerm}, ParDup ℓa true k₂ u u' → Coherent u →
        LabLe ℓa (argLab t ℓ) →
        ∃ W W' k', ReflTransGen (NormStepAt ℓs) (.app t'' u') W ∧
          ParDup ℓ true k' (.app t u) W' ∧ Sim ℓs W W' := by
    intro ℓ k₁ t t' hf _ ℓs hlS hℓ t'' s ct'' ℓa k₂ u u' hu cu hle
    have cu' : Coherent u' := (coherent_parDup hu cu).1
    obtain ⟨u₂, u₃, k₂', -, p2, n2, s2⟩ := parDup_mono hu cu hle
    obtain ⟨u₄, n4, s4⟩ := reflTransGen_normStep_mono n2 cu' (LabLe.argLab t hlS)
    have s24 : Sim (argLab t ℓs) u₄ u₂ :=
      (Sim.equivalence _).trans s4 (Sim.mono s2 (LabLe.argLab t hlS))
    have e1 : argLab t' ℓ = argLab t ℓ := argLab_parDup hf
    have e1s : argLab t' ℓs = argLab t ℓs := argLab_parDup_any hf ℓs
    have e2 : argLab t'' ℓs = argLab t' ℓs := by
      rcases s with e | e
      · rw [e]
      · exact e.argLab_eq hℓ _
    have cu₄ : Coherent u₄ := coherent_of_reflTransGen n4 cu'
    refine ⟨.app t'' u₄, .app t' u₂, k₁ + k₂', ?_, .app hf (by rw [e1]; exact p2), .inr ?_⟩
    · exact reflTransGen_map (fun w => .app t'' w)
        (fun _ _ h => .appR (by rw [e2, e1s]; exact h)) n4
    · exact .app hℓ (Sim.toSimP s ct'') (by rw [e2, e1s]; exact Sim.toSimP s24 cu₄)
  intro ℓ b k₁ t t' h
  induction h with
  | refl t => exact leaf (.refl t)
  | abs L hb _ => exact leaf (.abs L hb)
  | app h1 h2 _ _ => exact leaf (.app h1 h2)
  | pair h1 h2 _ _ => exact leaf (.pair h1 h2)
  | @dbl α k₀ k₁ t t₀ t₁ hn h0 h1 ih0 ih1 =>
    intro ct ℓs hlS hℓ t'' s ct'' ℓa k₂ u u' hu cu hle
    obtain ⟨T₀, T₁, rfl, s0, s1⟩ := PProjection.sim_pairE hℓ s
    have cu' : Coherent u' := (coherent_parDup hu cu).1
    have db : NormStepAt ℓs (.app (.pair α T₀ T₁) u')
        (.pair α (.app T₀ u') (.app T₁ u')) := .root hℓ (.inl (.inr (.inl .mk)))
    obtain ⟨_, cT₀, cT₁⟩ := ct''.pair_inv
    obtain ⟨W₀, W₀', k₀', n0, p0, r0⟩ :=
      ih0 ct (fin_le_compLab hℓ α false) (compLab_ne_T_of_ne_T hℓ α false) s0 cT₀ hu cu hle
    obtain ⟨W₁, W₁', k₁', n1, p1, r1⟩ :=
      ih1 ct (fin_le_compLab hℓ α true) (compLab_ne_T_of_ne_T hℓ α true) s1 cT₁ hu cu hle
    have pp : ParDup (.fin α) true (k₀' + k₁' + 1) (.app t u) (.pair α W₀' W₁') :=
      .dbl (fun _ _ _ e => by cases e) p0 p1
    have nn : ReflTransGen (NormStepAt ℓs) (.app (.pair α T₀ T₁) u') (.pair α W₀ W₁) :=
      (ReflTransGen.single db).trans (PProjection.reflTransGen_pairBoth n0 n1)
    have cW := coherent_of_reflTransGen nn (.app ct'' cu')
    have cW' := (coherent_parDup pp (.app ct cu)).1
    obtain ⟨_, cW₀, cW₁⟩ := cW.pair_inv
    exact ⟨_, _, _, nn, pp,
      .inr (simP_pair hℓ cW cW' (Sim.toSimP r0 cW₀) (Sim.toSimP r1 cW₁))⟩

/-! ## Free variables, `x`-trees, `Sim` -/

/-- A `ParDup` step adds no free variable. -/
lemma parDup_fv {x : ℕ} : ∀ {ℓ : Lab} {b : Bool} {k : ℕ} {t t' : LTerm}, ParDup ℓ b k t t' →
    x ∉ LTerm.fv t → x ∉ LTerm.fv t' := by
  intro ℓ b k t t' h
  induction h with
  | refl => exact id
  | dbl _ _ _ ih0 ih1 =>
    intro hx
    simp only [LTerm.fv, Finset.mem_union, not_or]
    exact ⟨ih0 hx, ih1 hx⟩
  | @abs ℓ b k t t' L _ ih =>
    intro hx
    obtain ⟨y, hy⟩ := exists_notMem_finset (L ∪ {x})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    have h1 : x ∉ LTerm.fv (openTerm t (.fvar y)) :=
      LTerm.notMem_fv_openRec_fvar y t 0 x hx (Ne.symm hy.2)
    exact fun hm => ih y hy.1 h1 (PProjection.fv_sub_openTerm t' 0 _ x hm)
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 =>
    intro hx
    simp only [LTerm.fv, Finset.mem_union, not_or] at hx ⊢
    exact ⟨ih1 hx.1, ih2 hx.2⟩

lemma xTree_var_parDup {x : ℕ} : ∀ {ℓ : Lab} {b : Bool} {k : ℕ} {s s' : LTerm}, ParDup ℓ b k s s' →
    s = .fvar x → XTree x ℓ s' := by
  intro ℓ b k s s' h
  induction h with
  | refl => intro e; subst e; exact .var
  | @dbl α _ _ _ _ _ _ _ _ ih0 ih1 =>
    intro e
    exact .pair (XTree.mono (ih0 e) (fin_le_comp α false))
      (XTree.mono (ih1 e) (fin_le_comp α true))
  | abs | app | pair => intro e; cases e

/-- A `ParDup` step from an `x`-tree ends in an `x`-tree. -/
lemma xTree_parDup {x : ℕ} : ∀ {ℓ : Lab} {s : LTerm}, XTree x ℓ s →
    ∀ {b : Bool} {k : ℕ} {s' : LTerm}, ParDup ℓ b k s s' → XTree x ℓ s' := by
  intro ℓ s h
  induction h with
  | var => intro b k s' hp; exact xTree_var_parDup hp rfl
  | tconv h1 h2 h3 =>
    intro b k s' hp
    obtain ⟨rfl, -⟩ := parDup_T hp h1
    exact .tconv h1 h2 h3
  | pair ha hb iha ihb =>
    intro b k s' hp
    cases hp with
    | refl => exact .pair ha hb
    | dbl hn => exact absurd rfl (hn _ _ _)
    | pair h1 h2 => exact .pair (iha h1) (ihb h2)

/-- **A `ParDup` step is transported along `Sim`.** -/
theorem parDup_sim : ∀ {ℓ : Lab} {b : Bool} {k : ℕ} {m m' : LTerm}, ParDup ℓ b k m m' →
    ∀ {n : LTerm}, Sim ℓ n m → ∃ n', ParDup ℓ b k n n' ∧ Sim ℓ n' m' := by
  have tcase : ∀ {b : Bool} {k : ℕ} {m m' : LTerm}, ParDup .T b k m m' → ∀ {n : LTerm},
      SimP .T n m → ∃ n', ParDup .T b k n n' ∧ Sim .T n' m' := fun h n hs => by
    obtain ⟨rfl, rfl⟩ := parDup_T h rfl
    exact ⟨n, .refl n, .inr hs⟩
  intro ℓ b k m m' h
  induction h with
  | refl t => intro n hs; exact ⟨n, .refl n, hs⟩
  | @dbl α k₀ k₁ t t₀ t₁ hn h0 h1 ih0 ih1 =>
    intro n hs
    rcases hs with rfl | hs
    · exact ⟨_, .dbl hn h0 h1, .inl rfl⟩
    have hn' : ∀ γ a c, n ≠ .pair γ a c := by
      rintro γ a c rfl
      cases hs with
      | pair => exact hn _ _ _ rfl
    obtain ⟨n₀, q0, r0⟩ := ih0 (.inr hs)
    obtain ⟨n₁, q1, r1⟩ := ih1 (.inr hs)
    have pq : ParDup (.fin α) true (k₀ + k₁ + 1) n (.pair α n₀ n₁) := .dbl hn' q0 q1
    have cn := (coherent_parDup pq hs.coherent.1).1
    have cm :=
      (coherent_parDup (.dbl hn h0 h1 : ParDup (.fin α) true (k₀ + k₁ + 1) t _) hs.coherent.2).1
    obtain ⟨_, cn₀, cn₁⟩ := cn.pair_inv
    exact ⟨_, pq, .inr (simP_pair (by simp) cn cm
      (Sim.toSimP (Sim.mono r0 (fin_le_comp α false)) cn₀)
      (Sim.toSimP (Sim.mono r1 (fin_le_comp α true)) cn₁))⟩
  | @abs ℓ b k t t' L hb ih =>
    intro n hs
    rcases hs with rfl | hs
    · exact ⟨_, .abs L hb, .inl rfl⟩
    by_cases hT : ℓ = .T
    · subst hT; exact tcase (.abs L hb) hs
    have cabs' : Coherent (.abs t') :=
        (coherent_parDup (.abs L hb : ParDup ℓ b k _ _) hs.coherent.2).1
    have cn0 := hs.coherent.1
    cases hs with
    | tpos => exact absurd rfl hT
    | @abs L' _ s _ _ hbody =>
      fresh z ∉ L ∪ L' ∪ LTerm.fv s ∪ LTerm.fv t' with ⟨zL, zL', zs, zt'⟩
      obtain ⟨v, q, r⟩ := ih z zL (.inr (hbody z zL'))
      have cs := coherent_openTerm cn0 (.fvar z)
      have cv : Coherent v := (coherent_parDup q cs).1
      have lt' := (coherent_openTerm cabs' (.fvar z)).lc
      have pp := parDup_close (b := b) z cs.lc cv.lc q
      rw [closeRec_openTerm_fvar zs] at pp
      have ss := simP_abs_close (z := z) hT cv lt' r
      rw [closeRec_openTerm_fvar zt'] at ss
      exact ⟨_, pp, .inr ss⟩
  | @app ℓ b k₁ k₂ t t' u u' h1 h2 ih1 ih2 =>
    intro n hs
    rcases hs with rfl | hs
    · exact ⟨_, .app h1 h2, .inl rfl⟩
    by_cases hT : ℓ = .T
    · subst hT; exact tcase (.app h1 h2) hs
    cases hs with
    | tpos => exact absurd rfl hT
    | @app _ s _ v _ _ hs1 hs2 =>
      have e1 : argLab t' ℓ = argLab t ℓ := argLab_parDup h1
      have e2 : argLab s ℓ = argLab t ℓ := hs1.argLab_eq hT _
      obtain ⟨s', q1, r1⟩ := ih1 (.inr hs1)
      obtain ⟨v', q2, r2⟩ := ih2 (n := v) (.inr (by rw [e1, ← e2]; exact hs2))
      have e3 : argLab s' ℓ = argLab s ℓ := argLab_parDup q1
      have cs' : Coherent s' := (coherent_parDup q1 hs1.coherent.1).1
      have cv' : Coherent v' := (coherent_parDup q2 hs2.coherent.1).1
      refine ⟨.app s' v', .app q1 (by rw [e3, e2, ← e1]; exact q2), .inr ?_⟩
      exact .app hT (Sim.toSimP r1 cs') (by rw [e3, e2, ← e1]; exact Sim.toSimP r2 cv')
  | @pair ℓ b α k₁ k₂ a a' c c' h1 h2 ih1 ih2 =>
    intro n hs
    rcases hs with rfl | hs
    · exact ⟨_, .pair h1 h2, .inl rfl⟩
    by_cases hT : ℓ = .T
    · subst hT; exact tcase (.pair h1 h2) hs
    have cn0 := hs.coherent.1
    have cm0 := hs.coherent.2
    cases hs with
    | tpos => exact absurd rfl hT
    | @pair _ _ a₂ _ c₂ _ _ _ _ hs0 hs1 =>
      obtain ⟨a₃, q0, r0⟩ := ih1 (.inr hs0)
      obtain ⟨c₃, q1, r1⟩ := ih2 (.inr hs1)
      have pq : ParDup ℓ b (k₁ + k₂) (.pair α a₂ c₂) (.pair α a₃ c₃) := .pair q0 q1
      have cn := (coherent_parDup pq cn0).1
      have cm := (coherent_parDup (.pair h1 h2 : ParDup ℓ b (k₁ + k₂) _ _) cm0).1
      obtain ⟨_, cn₀, cn₁⟩ := cn.pair_inv
      exact ⟨_, pq, .inr (simP_pair hT cn cm (Sim.toSimP r0 cn₀) (Sim.toSimP r1 cn₁))⟩

/-! ## Taking a `Cancel` redex first -/

lemma not_cancel_self {β : Lab} {u : LTerm} (h : CancelAt β u u) : False :=
  lt_irrefl _ (normWeight_lt_of_normStep (cStep_of_cancel h))

lemma CancelFirst.appL {β : Lab} {t t₁ u : LTerm}
    (h : CancelFirst β (.app t u) (.app t₁ u)) : CancelFirst β t t₁ := by
  rcases h with h | h
  · cases h with
    | root _ r => cases r
    | appL h => exact .inl h
    | appR h => exact (not_cancel_self h).elim
  · exact .inr fun Q hQ => h _ (.appL hQ)

lemma CancelFirst.appR {β : Lab} {t u u₁ : LTerm} (h : CancelFirst β (.app t u) (.app t u₁)) :
    CancelFirst (argLab t β) u u₁ := by
  rcases h with h | h
  · cases h with
    | root _ r => cases r
    | appL h => exact (not_cancel_self h).elim
    | appR h => exact .inl h
  · exact .inr fun Q hQ => h _ (.appR hQ)

lemma CancelFirst.pairL {β : Lab} {α : List Bool} {a a₁ c : LTerm}
    (h : CancelFirst β (.pair α a c) (.pair α a₁ c)) :
    Cancel β (.pair α a c) (.pair α a₁ c) ∨ CancelFirst (compLab α false β) a a₁ := by
  rcases h with h | h
  · cases h with
    | root _ r => exact .inl r
    | pairL h => exact .inr (.inl h)
    | pairR h => exact (not_cancel_self h).elim
  · exact .inr (.inr fun Q hQ => h _ (.pairL hQ))

lemma CancelFirst.pairR {β : Lab} {α : List Bool} {a c c₁ : LTerm}
    (h : CancelFirst β (.pair α a c) (.pair α a c₁)) :
    Cancel β (.pair α a c) (.pair α a c₁) ∨ CancelFirst (compLab α true β) c c₁ := by
  rcases h with h | h
  · cases h with
    | root _ r => exact .inl r
    | pairL h => exact (not_cancel_self h).elim
    | pairR h => exact .inr (.inl h)
  · exact .inr (.inr fun Q hQ => h _ (.pairR hQ))

lemma CancelFirst.abs {β : Lab} {t t₁ : LTerm} (h : CancelFirst β (.abs t) (.abs t₁))
    (hc : Coherent (.abs t)) :
    ∃ L : Finset ℕ, ∀ x ∉ L, CancelFirst β (openTerm t (.fvar x)) (openTerm t₁ (.fvar x)) := by
  rcases h with h | h
  · cases h with
    | root _ r => cases r
    | abs L _ _ h => exact ⟨L, fun x hx => .inl (h x hx)⟩
  · exact ⟨LTerm.fv t, fun x hx => .inr fun Q hQ =>
      h _ (cStep_abs_close (fun z y _ _ _ h => cancel_rn z y h) hx
        (normStep_lc (cStep_of_cancel hQ) (coherent_openTerm hc (.fvar x)).lc) hQ)⟩

/-- A non-normal term has a step that takes a `Cancel` redex first (`CancelFirst`). -/
lemma exists_cancelFirst {β : Lab} {M : LTerm} (h : ∃ P, NormStepAt β M P) :
    ∃ P, NormStepAt β M P ∧ CancelFirst β M P := by
  by_cases hc : ∃ Q, CancelAt β M Q
  · obtain ⟨Q, hQ⟩ := hc
    exact ⟨Q, cStep_of_cancel hQ, .inl hQ⟩
  · obtain ⟨P, hP⟩ := h
    exact ⟨P, hP, .inr fun Q hQ => hc ⟨Q, hQ⟩⟩

/-- A step from a non-pair with no `Cancel` redex makes no `Cancel` redex at the root. -/
lemma pair_index {β : Lab} {M P : LTerm} (hs : NormStepAt β M P) (hn : ∀ γ x y, M ≠ .pair γ x y)
    (hc : ∀ Q, ¬ CancelAt β M Q) {γ : List Bool} {a b : LTerm} (hP : P = .pair γ a b) (j : Bool) :
    ¬ Pre (γ ++ [j]) β := by
  intro hp
  cases hs with
  | root hβ r =>
    rcases r with (r | r | r) | r
    · cases r; exact hn _ _ _ rfl
    · cases r; cases hP; exact hc _ (.appL (.root hβ (.mk j hp)))
    · cases r with
      | @mk _ a' b' =>
        cases hP
        cases j
        · exact hc _ (.abs ∅ _ a' fun _ _ => by
            simp only [LTerm.openTerm, LTerm.openRec]; exact .root hβ (.mk false hp))
        · exact hc _ (.abs ∅ _ b' fun _ _ => by
            simp only [LTerm.openTerm, LTerm.openRec]; exact .root hβ (.mk true hp))
    · cases r with
      | @mk L _ m₁ m₂ n _ hx =>
        subst hP
        obtain ⟨x, hx'⟩ := exists_notMem_finset L
        obtain ⟨V₀, V₁, e, -, -⟩ := PProjection.sim_pairE hβ (hx x hx').2.1
        cases m₁ with
        | pair γ' c₀ c₁ =>
          simp only [LTerm.openTerm, LTerm.openRec, LTerm.pair.injEq] at e
          obtain ⟨rfl, -, -⟩ := e
          cases j
          · exact hc _ (.abs ∅ _ (.app c₀ m₂) fun _ _ => by
              simp only [LTerm.openTerm, LTerm.openRec]; exact .appL (.root hβ (.mk false hp)))
          · exact hc _ (.abs ∅ _ (.app c₁ m₂) fun _ _ => by
              simp only [LTerm.openTerm, LTerm.openRec]; exact .appL (.root hβ (.mk true hp)))
        | bvar => simp [LTerm.openTerm, LTerm.openRec] at e; split_ifs at e
        | _ => simp [LTerm.openTerm, LTerm.openRec] at e
  | abs => cases hP
  | appL => cases hP
  | appR => cases hP
  | pairL => exact hn _ _ _ rfl
  | pairR => exact hn _ _ _ rfl

end PProjection

end SPEta
