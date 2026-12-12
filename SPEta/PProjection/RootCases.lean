import SPEta.PProjection.CopyToolbox

/-!
# Root rules against `ParDup`, for `PProjection.HalfProj`

A `NormRule` step at the root against a `ParDup β false` step, whose doublings are strictly
inside. The `P` side does not move. The doubled side takes the same root rule first, so it takes
a real step at every view `ℓ' ≥ β` (`clause_of_root`).

## Main results

* `root_cancel`, `root_appDist`, `root_absDist`, `root_eta`: one lemma per root rule;
* `root_holds`: every root `NormRule` step is ½-projectable.
-/

namespace SPEta

open PreTerm (openTerm sz)

set_option autoImplicit false

namespace PProjection

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

/-- **`Cancel` at the root.** -/
theorem root_cancel {β : Lab} (hβ : β ≠ .T) {k : ℕ} {α : List Bool} {a₀ a₁ N : LTerm} (i : Bool)
    (hi : Pre (α ++ [i]) β) (cM : Coherent (.pair α a₀ a₁))
    (h : ParDup β false k (.pair α a₀ a₁) N) : HalfProj β (.pair α a₀ a₁)
      (if i then a₁ else a₀) N := by
  have hc : NormRule β (.pair α a₀ a₁) (if i then a₁ else a₀) := .inl (.inl (.mk i hi))
  cases h with
  | refl => exact halfProj_refl (.root hβ hc)
  | @pair _ _ _ k₀ k₁ _ a₀' _ a₁' h0 h1 =>
    obtain ⟨_, ca₀, ca₁⟩ := cM.pair_inv
    have r1 : NormRule β (.pair α a₀' a₁') (if i then a₁' else a₀') := .inl (.inl (.mk i hi))
    have n1 : NormStepAt β (.pair α a₀' a₁') (if i then a₁' else a₀') := .root hβ r1
    have cN : Coherent (.pair α a₀' a₁') :=
        (coherent_parDup (.pair h0 h1 : ParDup β false (k₀ + k₁) _ _) cM).1
    have cN₁ := coherent_of_normStep n1 cN
    cases i
    · obtain ⟨u'', u''', k'', -, p, n, s⟩ := parDup_mono h0 ca₀ (PProjection.comp_le_of_pre hβ hi)
      exact ⟨u'', u''', k'', p, .head n1 n, s,
        fun ℓ' hle hst => clause_of_root r1 n cN₁ ℓ' hle hst⟩
    · obtain ⟨u'', u''', k'', -, p, n, s⟩ := parDup_mono h1 ca₁ (PProjection.comp_le_of_pre hβ hi)
      exact ⟨u'', u''', k'', p, .head n1 n, s,
        fun ℓ' hle hst => clause_of_root r1 n cN₁ ℓ' hle hst⟩

/-- **`AppDist` at the root.** -/
theorem root_appDist {β : Lab} (hβ : β ≠ .T) {k : ℕ} {α : List Bool} {a₀ a₁ c N : LTerm}
    (cM : Coherent (.app (.pair α a₀ a₁) c)) (h : ParDup β false k (.app (.pair α a₀ a₁) c) N) :
    HalfProj β (.app (.pair α a₀ a₁) c) (.pair α (.app a₀ c) (.app a₁ c)) N := by
  have hd : NormRule β (.app (.pair α a₀ a₁) c) (.pair α (.app a₀ c) (.app a₁ c)) :=
    .inl (.inr (.inl .mk))
  cases h with
  | refl => exact halfProj_refl (.root hβ hd)
  | @app _ _ k₁ k₂ _ H' _ c' h1 h2 =>
    obtain ⟨cH, cc⟩ := Coherent.app_inv cM
    obtain ⟨_, ca₀, ca₁⟩ := cH.pair_inv
    -- the head stays a pair `[a₀',a₁']_α`, with `ParDup` steps in the components
    have hH : ∃ a₀' a₁' j₀ j₁, H' = .pair α a₀' a₁' ∧
        ParDup (compLab α false β) true j₀ a₀ a₀' ∧ ParDup (compLab α true β) true j₁ a₁ a₁' := by
      cases h1 with
      | refl => exact ⟨a₀, a₁, 0, 0, rfl, .refl _, .refl _⟩
      | pair g0 g1 => exact ⟨_, _, _, _, rfl, g0, g1⟩
    obtain ⟨a₀', a₁', j₀, j₁, rfl, g0, g1⟩ := hH
    have cN : Coherent (.app (.pair α a₀' a₁') c') :=
      (coherent_parDup (.app h1 h2 : ParDup β false (k₁ + k₂) _ _) cM).1
    obtain ⟨cH', cc'⟩ := Coherent.app_inv cN
    obtain ⟨_, ca₀', ca₁'⟩ := cH'.pair_inv
    have e : argLab (.pair α a₀' a₁') β = .nil := by simp [argLab_pair, hβ]
    rw [e] at h2
    have hT0 := compLab_ne_T_of_ne_T hβ α false
    have hT1 := compLab_ne_T_of_ne_T hβ α true
    obtain ⟨W₀, W₀', k₀', n0, p0, r0⟩ :=
      app_absorb g0 ca₀ (LabLe.refl _) hT0 (.inl rfl) ca₀' h2 cc (LabLe.nil_le _)
    obtain ⟨W₁, W₁', k₁', n1, p1, r1⟩ :=
      app_absorb g1 ca₁ (LabLe.refl _) hT1 (.inl rfl) ca₁' h2 cc (LabLe.nil_le _)
    have db : NormStepAt β (.app (.pair α a₀' a₁') c') (.pair α (.app a₀' c') (.app a₁' c')) :=
      .root hβ (.inl (.inr (.inl .mk)))
    have nn := PProjection.reflTransGen_pairBoth (α := α) n0 n1
    have pp : ParDup β true (k₀' + k₁') (.pair α (.app a₀ c) (.app a₁ c)) (.pair α W₀' W₁') :=
      .pair p0 p1
    have cW := coherent_of_reflTransGen (ReflTransGen.head db nn) cN
    have cW' := (coherent_parDup pp (coherent_of_normStep (.root hβ hd) cM)).1
    obtain ⟨_, cW₀, cW₁⟩ := cW.pair_inv
    exact ⟨_, _, _, pp, .head db nn,
      .inr (simP_pair hβ cW cW' (Sim.toSimP r0 cW₀) (Sim.toSimP r1 cW₁)),
      fun ℓ' hle hst => clause_of_root (N₁ := .pair α (.app a₀' c') (.app a₁' c'))
        (.inl (.inr (.inl .mk))) nn (coherent_of_normStep db cN) ℓ' hle hst⟩

/-- **`AbsDist` at the root.** -/
theorem root_absDist {β : Lab} (hβ : β ≠ .T) {k : ℕ} {α : List Bool} {a b N : LTerm}
    (cM : Coherent (.abs (.pair α a b))) (h : ParDup β false k (.abs (.pair α a b)) N) :
    HalfProj β (.abs (.pair α a b)) (.pair α (.abs a) (.abs b)) N := by
  have hl : NormRule β (.abs (.pair α a b)) (.pair α (.abs a) (.abs b)) := .inl (.inr (.inr .mk))
  cases h with
  | refl => exact halfProj_refl (.root hβ hl)
  | @abs _ _ _ _ t' L hb =>
    have cN : Coherent (.abs t') :=
      (coherent_parDup (.abs L hb : ParDup β false k _ _) cM).1
    fresh z ∉ L ∪ LTerm.fv a ∪ LTerm.fv b ∪ LTerm.fv t' with ⟨zL, za, zb, zt'⟩
    have hp := hb z zL
    have ht' : ∃ γ a' b', t' = .pair γ a' b' := by
      cases t' with
      | pair γ a' b' => exact ⟨γ, a', b', rfl⟩
      | bvar n =>
        simp only [LTerm.openTerm, LTerm.openRec] at hp
        split at hp <;> cases hp
      | _ => simp only [LTerm.openTerm, LTerm.openRec] at hp; cases hp
    obtain ⟨γ, a', b', rfl⟩ := ht'
    simp only [LTerm.fv, Finset.mem_union, not_or] at zt'
    obtain ⟨za', zb'⟩ := zt'
    change ParDup β false k (.pair α (openTerm a (.fvar z)) (openTerm b (.fvar z)))
      (.pair γ (openTerm a' (.fvar z)) (openTerm b' (.fvar z))) at hp
    have hcomp : ∃ j₀ j₁, ParDup (compLab α false β) true j₀ (openTerm a (.fvar z))
        (openTerm a' (.fvar z)) ∧ ParDup (compLab α true β) true j₁ (openTerm b (.fvar z))
        (openTerm b' (.fvar z)) ∧ α = γ := by
      generalize openTerm a (.fvar z) = A at hp ⊢
      generalize openTerm b (.fvar z) = B at hp ⊢
      generalize openTerm a' (.fvar z) = A' at hp ⊢
      generalize openTerm b' (.fvar z) = B' at hp ⊢
      cases hp with
      | refl => exact ⟨0, 0, .refl _, .refl _, rfl⟩
      | pair g0 g1 => exact ⟨_, _, g0, g1, rfl⟩
    obtain ⟨j₀, j₁, g0, g1, rfl⟩ := hcomp
    have cP : Coherent (.pair α (.abs a) (.abs b)) := coherent_of_normStep (.root hβ hl) cM
    obtain ⟨_, cAa, cAb⟩ := cP.pair_inv
    have lb : NormStepAt β (.abs (.pair α a' b')) (.pair α (.abs a') (.abs b')) :=
      .root hβ (.inl (.inr (.inr .mk)))
    have cL := coherent_of_normStep lb cN
    obtain ⟨_, cAa', cAb'⟩ := cL.pair_inv
    have co := coherent_openTerm cM (.fvar z)
    have co' := coherent_openTerm cN (.fvar z)
    obtain ⟨_, coa, cob⟩ := co.pair_inv
    obtain ⟨_, coa', cob'⟩ := co'.pair_inv
    have hT0 := compLab_ne_T_of_ne_T hβ α false
    have hT1 := compLab_ne_T_of_ne_T hβ α true
    obtain ⟨W₀, W₀', k₀', n0, p0, r0⟩ := abs_absorb z g0 coa.lc (LabLe.refl _) hT0
      (by rw [closeRec_openTerm_fvar za]; exact cAa) (.inl rfl) coa'
          (by rw [closeRec_openTerm_fvar za']; exact cAa')
    obtain ⟨W₁, W₁', k₁', n1, p1, r1⟩ := abs_absorb z g1 cob.lc (LabLe.refl _) hT1
      (by rw [closeRec_openTerm_fvar zb]; exact cAb) (.inl rfl) cob'
          (by rw [closeRec_openTerm_fvar zb']; exact cAb')
    rw [closeRec_openTerm_fvar za'] at n0
    rw [closeRec_openTerm_fvar zb'] at n1
    rw [closeRec_openTerm_fvar za] at p0
    rw [closeRec_openTerm_fvar zb] at p1
    have nn := PProjection.reflTransGen_pairBoth (α := α) n0 n1
    have pp : ParDup β true (k₀' + k₁') (.pair α (.abs a) (.abs b)) (.pair α W₀' W₁') := .pair p0 p1
    have cW := coherent_of_reflTransGen (ReflTransGen.head lb nn) cN
    have cW' := (coherent_parDup pp cP).1
    obtain ⟨_, cW₀, cW₁⟩ := cW.pair_inv
    exact ⟨_, _, _, pp, .head lb nn,
      .inr (simP_pair hβ cW cW' (Sim.toSimP r0 cW₀) (Sim.toSimP r1 cW₁)),
      fun ℓ' hle hst => clause_of_root (N₁ := .pair α (.abs a') (.abs b'))
        (.inl (.inr (.inr .mk))) nn cL ℓ' hle hst⟩

/-! ## `EtaN` at the root -/

/-- **`EtaN` at the root.** -/
theorem root_eta {β : Lab} (hβ : β ≠ .T) {k : ℕ} {m₁ m₂ n N : LTerm} (L : Finset ℕ)
    (hn : n.lc) (hx : ∀ x ∉ L, x ∉ LTerm.fv n ∧ Sim β (openTerm m₁ (.fvar x)) n ∧
      XTree x (argLab (openTerm m₁ (.fvar x)) β) (openTerm m₂ (.fvar x)))
    (cM : Coherent (.abs (.app m₁ m₂))) (h : ParDup β false k (.abs (.app m₁ m₂)) N) :
    HalfProj β (.abs (.app m₁ m₂)) n N := by
  cases h with
  | refl => exact halfProj_refl (.root hβ (.inr (.mk L hn hx)))
  | @abs _ _ _ _ t' L' hb =>
    obtain ⟨z, hz⟩ := exists_notMem_finset
      (L ∪ L' ∪ LTerm.fv m₁ ∪ LTerm.fv m₂ ∪ LTerm.fv t' ∪ LTerm.fv n)
    simp only [Finset.mem_union, not_or] at hz
    obtain ⟨⟨⟨⟨⟨zL, zL'⟩, zm₁⟩, zm₂⟩, zt'⟩, zn⟩ := hz
    have hp := hb z zL'
    have ht' : ∃ m₁' m₂', t' = .app m₁' m₂' := by
      cases t' with
      | app m₁' m₂' => exact ⟨m₁', m₂', rfl⟩
      | bvar i =>
        simp only [LTerm.openTerm, LTerm.openRec] at hp
        split at hp <;> cases hp
      | _ => simp only [LTerm.openTerm, LTerm.openRec] at hp; cases hp
    obtain ⟨m₁', m₂', rfl⟩ := ht'
    simp only [LTerm.fv, Finset.mem_union, not_or] at zt'
    obtain ⟨zm₁', zm₂'⟩ := zt'
    -- the components, at every fresh variable
    have comp : ∀ x, x ∉ L' → ∃ j₁ j₂, ParDup β false j₁ (openTerm m₁ (.fvar x))
        (openTerm m₁' (.fvar x)) ∧ ParDup (argLab m₁' β) true j₂ (openTerm m₂ (.fvar x))
        (openTerm m₂' (.fvar x)) := by
      intro x hxL
      have hq := hb x hxL
      change ParDup β false k (.app (openTerm m₁ (.fvar x)) (openTerm m₂ (.fvar x)))
        (.app (openTerm m₁' (.fvar x)) (openTerm m₂' (.fvar x))) at hq
      have e := argLab_openRec 0 x β m₁'
      unfold LTerm.openTerm at hq ⊢
      rw [← e]
      generalize LTerm.openRec 0 (.fvar x) m₁ = A at hq ⊢
      generalize LTerm.openRec 0 (.fvar x) m₂ = B at hq ⊢
      generalize LTerm.openRec 0 (.fvar x) m₁' = A' at hq ⊢
      generalize LTerm.openRec 0 (.fvar x) m₂' = B' at hq ⊢
      cases hq with
      | refl => exact ⟨0, 0, .refl _, .refl _⟩
      | app g1 g2 => exact ⟨_, _, g1, g2⟩
    obtain ⟨j₁, j₂, g1, g2⟩ := comp z zL'
    obtain ⟨-, sz, -⟩ := hx z zL
    obtain ⟨n', q, r⟩ := parDup_sim g1 ((Sim.equivalence _).symm sz)
    have zn' : z ∉ LTerm.fv n' := parDup_fv q zn
    have ln' : n'.lc := parDup_lc q hn
    have eta : EtaN β (.abs (.app m₁' m₂')) n' := by
      refine .mk (L ∪ L' ∪ {z} ∪ LTerm.fv n') ln' (fun x hxL => ?_)
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hxL
      obtain ⟨⟨⟨xL, xL'⟩, xz⟩, xn'⟩ := hxL
      refine ⟨xn', ?_, ?_⟩
      · have := Sim.rn z x ((Sim.equivalence _).symm r)
        rwa [rn_openTerm_fresh zm₁', rn_notMem zn'] at this
      · obtain ⟨j₁', j₂', g1x, g2x⟩ := comp x xL'
        obtain ⟨-, -, tx⟩ := hx x xL
        have ea : argLab (openTerm m₁' (.fvar x)) β = argLab m₁' β := argLab_openRec 0 x β m₁'
        have eb : argLab (openTerm m₁ (.fvar x)) β = argLab m₁' β := by
          rw [← argLab_parDup g1x, ea]
        rw [ea]
        rw [eb] at tx
        exact xTree_parDup tx g2x
    have st : NormStepAt β (.abs (.app m₁' m₂')) n' := .root hβ (.inr eta)
    have cN : Coherent (.abs (.app m₁' m₂')) :=
      (coherent_parDup (.abs L' hb : ParDup β false k _ (.abs (.app m₁' m₂'))) cM).1
    exact ⟨n', n', j₁, parDup_flag q, .single st, .inl rfl,
      fun ℓ' hle hst => clause_of_root (.inr eta) .refl (coherent_of_normStep st cN) ℓ' hle hst⟩

/-- **A root `NormRule` step is ½-projectable** against a `ParDup β false` step. -/
theorem root_holds {β : Lab} {k : ℕ} {M N P : LTerm} (hβ : β ≠ .T) (cM : Coherent M)
    (_wM : Wf β M) (h : ParDup β false k M N) (r : NormRule β M P) : HalfProj β M P N := by
  rcases r with (hc | hd | hl) | he
  · cases hc with
    | mk i hi => exact root_cancel hβ i hi cM h
  · cases hd; exact root_appDist hβ cM h
  · cases hl; exact root_absDist hβ cM h
  · cases he with
    | mk L hn hx => exact root_eta hβ L hn hx cM h

end PProjection

end SPEta
