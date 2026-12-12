import SPEta.PProjection.RootCases

/-!
# `DupStepReach` from the doubled-root case `DoubledRoot`

`halfProj_parDup` is ½-projectability for `ParDup` with the count-free `HalfProj`, for a step
taken `Cancel`-first (`CancelFirst`); a `Cancel` step inside a pair that is also a `Cancel` step at
the root goes to the root case. It runs by induction on the number of doublings and, inside, on
the `NormStepAt` step, with the root cases from `PProjection.RootCases` and the doubled root as
the hypothesis `DoubledRoot` (discharged by `PProjection.doubledRoot`).

The clause of `HalfProj` at a view `ℓ' ≥ ℓ` goes through contexts by `normStep_lift_or_sim`.
At `ℓ'` the step inside the context is the same step, or a `Sim` step; in the second case the
whole step would be a `Sim` step, which is impossible (`not_step_sim`).

`dupReach_of_parDup` runs by induction on `(normWeight .nil N, k)`:

* the ½-projectable branch always has a real step on the doubled side (`HalfProj` at
  `ℓ' = .nil`);
* the branch where `M` is `NormalAt .nil` splits off a doubling with `parDup_split`, which changes
  the target to `N₂` with `N ↠ N₁ ~ N₂` (`ReflTransGen (NormStepAt .nil)`, then `Sim .nil`).

## Main results

* `halfProj_parDup`, `dupReach_of_parDup`;
* `dupStepReach_of_doubledRoot : DoubledRoot → DupStepReach`.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace PProjection

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

/-- `HalfProj` for the opened bodies of an abstraction gives `HalfProj` for the abstraction. -/
theorem halfProj_abs {β : Lab} {k : ℕ} {t t₁ t' : LTerm} (L L' L₀ : Finset ℕ)
    (hs : ∀ x ∉ L, NormStepAt β (openTerm t (.fvar x)) (openTerm t₁ (.fvar x)))
    (cM : Coherent (.abs t))
    (hb : ∀ x ∉ L', ParDup β false k (openTerm t (.fvar x)) (openTerm t' (.fvar x)))
    (H : ∀ x ∉ L₀,
      HalfProj β (openTerm t (.fvar x)) (openTerm t₁ (.fvar x)) (openTerm t' (.fvar x))) :
    HalfProj β (.abs t) (.abs t₁) (.abs t') := by
  have hst : NormStepAt β (.abs t) (.abs t₁) := CStep.abs L t t₁ hs
  have hβ : β ≠ .T := CStep.ne_T hst
  have cN : Coherent (.abs t') := (coherent_parDup (.abs L' hb : ParDup β true k _ _) cM).1
  fresh z ∉ L ∪ L' ∪ L₀ ∪ LTerm.fv t ∪ LTerm.fv t' ∪ LTerm.fv t₁ with
    ⟨zL, zL', zL₀, zt, zt', zt₁⟩
  have co : Coherent (openTerm t (.fvar z)) := coherent_openTerm cM (.fvar z)
  have co₁ : Coherent (openTerm t₁ (.fvar z)) := coherent_of_normStep (hs z zL) co
  have co' : Coherent (openTerm t' (.fvar z)) := coherent_openTerm cN (.fvar z)
  obtain ⟨O, O', k', a2, a3, a4, a5⟩ := H z zL₀
  have cO' : Coherent O' := coherent_of_reflTransGen a3 co'
  have nO := reflTransGen_normStep_abs_close zt' co'.lc a3
  have cAP : Coherent (.abs (LabRename.closeRec 0 z (openTerm t₁ (.fvar z)))) := by
    rw [closeRec_openTerm_fvar zt₁]; exact coherent_of_normStep hst cM
  have cAO : Coherent (.abs (LabRename.closeRec 0 z O')) := coherent_of_reflTransGen nO cN
  obtain ⟨W, W', k'', n, p, s⟩ :=
    abs_absorb z a2 co₁.lc (LabLe.refl β) hβ cAP a4 cO' cAO
  rw [closeRec_openTerm_fvar zt₁] at p
  refine ⟨W', W, k'', p, nO.trans n, s, ?_⟩
  intro ℓ' hle hst'
  have hT' := CStep.ne_T hst'
  rcases normStep_lift_or_sim (hs z zL) co hle with st | sm
  · obtain ⟨N'', tg, sN⟩ := a5 ℓ' hle st
    have tg' := PProjection.transGen_abs_close zt' co'.lc tg
    have cN'' : Coherent N'' := coherent_of_reflTransGen tg.to_reflTransGen co'
    have sA : Sim ℓ' (.abs (LabRename.closeRec 0 z N''))
        (.abs (LabRename.closeRec 0 z O')) := .inr (simP_abs_close hT' cN'' cO'.lc sN)
    exact transGen_extend tg' sA cAO n hle
  · exfalso
    have := simP_abs_close hT' (z := z) co (normStep_lc (hs z zL) co.lc) sm
    rw [closeRec_openTerm_fvar zt, closeRec_openTerm_fvar zt₁] at this
    exact not_step_sim hst' (.inr this)

/-- `HalfProj` for a step in the function of an application gives it for the application. -/
theorem halfProj_appL {β : Lab} {k₁ k₂ : ℕ} {t t₁ t' u u' : LTerm} (hs : NormStepAt β t t₁)
    (ct : Coherent t) (cu : Coherent u) (h1 : ParDup β false k₁ t t')
    (h2 : ParDup (argLab t' β) true k₂ u u') (H : HalfProj β t t₁ t') :
    HalfProj β (.app t u) (.app t₁ u) (.app t' u') := by
  have hβ : β ≠ .T := CStep.ne_T hs
  obtain ⟨O₁, O₁', k₁', a2, a3, a4, a5⟩ := H
  have ct' : Coherent t' := (coherent_parDup h1 ct).1
  have cu' : Coherent u' := (coherent_parDup h2 cu).1
  have cO₁' : Coherent O₁' := coherent_of_reflTransGen a3 ct'
  have hleP : LabLe (argLab t' β) (argLab t₁ β) := by
    rw [argLab_parDup h1]; exact argLab_le_cStep headSafe_normRule hs
  have nO := reflTransGen_map (S := NormStepAt _) (fun w => .app w u') (fun _ _ h => .appL h) a3
  obtain ⟨W, W', k'', n, p, s⟩ :=
    app_absorb a2 (coherent_of_normStep hs ct) (LabLe.refl β) hβ a4 cO₁' h2 cu hleP
  refine ⟨W', W, k'', p, nO.trans n, s, ?_⟩
  intro ℓ' hle hst'
  have hT' := CStep.ne_T hst'
  rcases normStep_lift_or_sim hs ct hle with st | sm
  · obtain ⟨N'', tg, sN⟩ := a5 ℓ' hle st
    have tg' := PProjection.transGen_map (fun w => .app w u') (fun _ _ h => .appL h) tg
    have sA : Sim ℓ' (.app N'' u') (.app O₁' u') := by
      rcases sN with e | sp
      · exact .inl (by rw [e])
      · exact .inr (.app hT' sp (SimP.refl cu' _))
    exact transGen_extend tg' sA (.app cO₁' cu') n hle
  · exfalso
    have sim : Sim ℓ' (.app t u) (.app t₁ u) := by
      rcases sm with e | sp
      · exact .inl (by rw [e])
      · exact .inr (.app hT' sp (SimP.refl cu _))
    exact not_step_sim hst' sim

/-- `HalfProj` for a step in the argument of an application gives it for the application. -/
theorem halfProj_appR {β : Lab} {k₁ k₂ : ℕ} {t t' u u₁ u' : LTerm}
    (hs : NormStepAt (argLab t β) u u₁) (ct : Coherent t) (cu : Coherent u)
    (h1 : ParDup β false k₁ t t') (h2 : ParDup (argLab t β) true k₂ u u')
    (H : HalfProj (argLab t β) u u₁ u') : HalfProj β (.app t u) (.app t u₁) (.app t' u') := by
  have hβ : β ≠ .T := CStep.ne_T (CStep.appR hs : NormStepAt β (.app t u) (.app t u₁))
  have e : argLab t' β = argLab t β := argLab_parDup h1
  obtain ⟨O₂, O₂', k₂', a2, a3, a4, a5⟩ := H
  have ct' : Coherent t' := (coherent_parDup h1 ct).1
  have cu' : Coherent u' := (coherent_parDup h2 cu).1
  have cO₂' : Coherent O₂' := coherent_of_reflTransGen a3 cu'
  refine ⟨.app t' O₂, .app t' O₂', k₁ + k₂', .app h1 (by rw [e]; exact a2),
    reflTransGen_map (fun w => .app t' w) (fun _ _ h => .appR (by rw [e]; exact h)) a3,
    .inr (.app hβ (SimP.refl ct' β) (by rw [e]; exact Sim.toSimP a4 cO₂')), ?_⟩
  intro ℓ' hle hst'
  have hT' := CStep.ne_T hst'
  have e' : argLab t' ℓ' = argLab t ℓ' := argLab_parDup_any h1 ℓ'
  rcases normStep_lift_or_sim hs cu (hle.argLab t) with st | sm
  · obtain ⟨N'', tg, sN⟩ := a5 _ (hle.argLab t) st
    refine ⟨.app t' N'', PProjection.transGen_map (fun w => .app t' w)
      (fun _ _ h => .appR (by rw [e']; exact h)) tg, ?_⟩
    rcases sN with e2 | sp
    · exact .inl (by rw [e2])
    · exact .inr (.app hT' (SimP.refl ct' _) (by rw [e']; exact sp))
  · exfalso
    have sim : Sim ℓ' (.app t u) (.app t u₁) := by
      rcases sm with e2 | sp
      · exact .inl (by rw [e2])
      · exact .inr (.app hT' (SimP.refl ct _) sp)
    exact not_step_sim hst' sim

/-- `HalfProj` for a step in the left component of a pair gives `HalfProj` for the pair. -/
theorem halfProj_pairL {β : Lab} {α : List Bool} {k₁ k₂ : ℕ} {a a₁ a' c c' : LTerm}
    (hs : NormStepAt (compLab α false β) a a₁) (cM : Coherent (.pair α a c))
    (h1 : ParDup (compLab α false β) true k₁ a a') (h2 : ParDup (compLab α true β) true k₂ c c')
    (H : HalfProj (compLab α false β) a a₁ a') :
    HalfProj β (.pair α a c) (.pair α a₁ c) (.pair α a' c') := by
  have hst : NormStepAt β (.pair α a c) (.pair α a₁ c) := .pairL hs
  have hβ : β ≠ .T := CStep.ne_T hst
  obtain ⟨_, ca, cc⟩ := cM.pair_inv
  have cN := (coherent_parDup (.pair h1 h2 : ParDup β true (k₁ + k₂) _ _) cM).1
  have cc' : Coherent c' := (coherent_parDup h2 cc).1
  obtain ⟨O₁, O₁', k₁', a2, a3, a4, a5⟩ := H
  have hP : Coherent (.pair α a₁ c) := coherent_of_normStep hst cM
  have pp : ParDup β true (k₁' + k₂) (.pair α a₁ c) (.pair α O₁ c') := .pair a2 h2
  have n3 := reflTransGen_map (S := NormStepAt _) (fun w => .pair α w c')
      (fun _ _ h => .pairL h) a3
  have cO' := coherent_of_reflTransGen n3 cN
  refine ⟨.pair α O₁ c', .pair α O₁' c', k₁' + k₂, pp, n3, ?_, ?_⟩
  · have cO := (coherent_parDup pp hP).1
    obtain ⟨_, cO₁', _⟩ := cO'.pair_inv
    exact .inr (simP_pair hβ cO' cO (Sim.toSimP a4 cO₁') (SimP.refl cc' _))
  · intro ℓ' hle hst'
    have hT' := CStep.ne_T hst'
    rcases normStep_lift_or_sim hs ca (hle.compLab α false) with st | sm
    · obtain ⟨N'', tg, sN⟩ := a5 _ (hle.compLab α false) st
      have tg' := PProjection.transGen_map (fun w => .pair α w c') (fun _ _ h => .pairL h) tg
      refine ⟨_, tg', ?_⟩
      have cA := coherent_of_reflTransGen tg'.to_reflTransGen cN
      rcases sN with e2 | sp
      · exact .inl (by rw [e2])
      · exact .inr (simP_pair hT' cA cO' sp (SimP.refl cc' _))
    · exfalso
      have sim : Sim ℓ' (.pair α a c) (.pair α a₁ c) := by
        rcases sm with e2 | sp
        · exact .inl (by rw [e2])
        · exact .inr (simP_pair hT' cM hP sp (SimP.refl cc _))
      exact not_step_sim hst' sim

/-- `HalfProj` for a step in the right component of a pair gives `HalfProj` for the pair. -/
theorem halfProj_pairR {β : Lab} {α : List Bool} {k₁ k₂ : ℕ} {a a' c c₁ c' : LTerm}
    (hs : NormStepAt (compLab α true β) c c₁) (cM : Coherent (.pair α a c))
    (h1 : ParDup (compLab α false β) true k₁ a a') (h2 : ParDup (compLab α true β) true k₂ c c')
    (H : HalfProj (compLab α true β) c c₁ c') :
    HalfProj β (.pair α a c) (.pair α a c₁) (.pair α a' c') := by
  have hst : NormStepAt β (.pair α a c) (.pair α a c₁) := .pairR hs
  have hβ : β ≠ .T := CStep.ne_T hst
  obtain ⟨_, ca, cc⟩ := cM.pair_inv
  have cN := (coherent_parDup (.pair h1 h2 : ParDup β true (k₁ + k₂) _ _) cM).1
  have ca' : Coherent a' := (coherent_parDup h1 ca).1
  obtain ⟨O₂, O₂', k₂', a2, a3, a4, a5⟩ := H
  have hP : Coherent (.pair α a c₁) := coherent_of_normStep hst cM
  have pp : ParDup β true (k₁ + k₂') (.pair α a c₁) (.pair α a' O₂) := .pair h1 a2
  have n3 := reflTransGen_map (S := NormStepAt _) (fun w => .pair α a' w)
      (fun _ _ h => .pairR h) a3
  have cO' := coherent_of_reflTransGen n3 cN
  refine ⟨.pair α a' O₂, .pair α a' O₂', k₁ + k₂', pp, n3, ?_, ?_⟩
  · have cO := (coherent_parDup pp hP).1
    obtain ⟨_, _, cO₂'⟩ := cO'.pair_inv
    exact .inr (simP_pair hβ cO' cO (SimP.refl ca' _) (Sim.toSimP a4 cO₂'))
  · intro ℓ' hle hst'
    have hT' := CStep.ne_T hst'
    rcases normStep_lift_or_sim hs cc (hle.compLab α true) with st | sm
    · obtain ⟨N'', tg, sN⟩ := a5 _ (hle.compLab α true) st
      have tg' := PProjection.transGen_map (fun w => .pair α a' w) (fun _ _ h => .pairR h) tg
      refine ⟨_, tg', ?_⟩
      have cA := coherent_of_reflTransGen tg'.to_reflTransGen cN
      rcases sN with e2 | sp
      · exact .inl (by rw [e2])
      · exact .inr (simP_pair hT' cA cO' (SimP.refl ca' _) sp)
    · exfalso
      have sim : Sim ℓ' (.pair α a c) (.pair α a c₁) := by
        rcases sm with e2 | sp
        · exact .inl (by rw [e2])
        · exact .inr (simP_pair hT' cM hP (SimP.refl ca _) sp)
      exact not_step_sim hst' sim

/-- `halfProj_parDup` with fuel `K` bounding the number of doublings. -/
theorem halfProj_parDup_aux (hD : DoubledRoot) : ∀ (K : ℕ) {β : Lab} {M P : LTerm},
    NormStepAt β M P → CancelFirst β M P → ∀ {b : Bool} {k : ℕ} {N : LTerm}, k ≤ K →
      Coherent M → Wf β M → ParDup β b k M N → HalfProj β M P N := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ihK =>
  have dcase : ∀ {α : List Bool} {k₀ k₁ : ℕ} {M M₀ M₁ P : LTerm}, k₀ + k₁ + 1 ≤ K →
      Coherent M → Wf (.fin α) M → (∀ γ x y, M ≠ .pair γ x y) →
      ParDup (.fin α) true k₀ M M₀ → ParDup (.fin α) true k₁ M M₁ → CancelFirst (.fin α) M P →
      NormStepAt (.fin α) M P → HalfProj (.fin α) M P (.pair α M₀ M₁) :=
    fun hK cM wM hn h0 h1 hf hs =>
      hD (fun hj cM' wM' hp' hf' hs' => ihK _ (by omega) hs' hf' le_rfl cM' wM' hp')
        cM wM hn h0 h1 hf hs
  have rootc : ∀ {β : Lab} {M P : LTerm}, β ≠ .T → NormRule β M P → CancelFirst β M P →
      ∀ {b : Bool} {k : ℕ} {N : LTerm}, k ≤ K → Coherent M → Wf β M → ParDup β b k M N →
        HalfProj β M P N := by
    intro β M P hβ r hf b k N hK cM wM h
    cases h with
    | refl => exact halfProj_refl (.root hβ r)
    | dbl hn h0 h1 => exact dcase hK cM wM hn h0 h1 hf (.root hβ r)
    | abs L hb => exact root_holds hβ cM wM (.abs L hb) r
    | app h1 h2 => exact root_holds hβ cM wM (.app h1 h2) r
    | pair h1 h2 => exact root_holds hβ cM wM (.pair h1 h2) r
  intro β M P hs
  induction hs with
  | root hβ r => exact fun hf => rootc hβ r hf
  | @abs L β t t₁ hs ih =>
    intro hf b k N hK cM wM h
    have hst : NormStepAt β (.abs t) (.abs t₁) := CStep.abs L t t₁ hs
    cases h with
    | refl => exact halfProj_refl hst
    | dbl hn h0 h1 => exact dcase hK cM wM hn h0 h1 hf hst
    | @abs _ _ _ _ t' L' hb =>
      obtain ⟨L₃, hL₃⟩ := hf.abs cM
      refine halfProj_abs L L' (L ∪ L' ∪ L₃) hs cM hb fun z hz => ?_
      simp only [Finset.mem_union, not_or] at hz
      exact ih z hz.1.1 (hL₃ z hz.2) hK (coherent_openTerm cM (.fvar z))
        ((wf_openRec 0 z t β).2 wM.2) (hb z hz.1.2)
  | @appL β t t₁ u hs ih =>
    intro hf b k N hK cM wM h
    have hst : NormStepAt β (.app t u) (.app t₁ u) := .appL hs
    obtain ⟨ct, cu⟩ := Coherent.app_inv cM
    cases h with
    | refl => exact halfProj_refl hst
    | dbl hn h0 h1 => exact dcase hK cM wM hn h0 h1 hf hst
    | app h1 h2 => exact halfProj_appL hs ct cu h1 h2 (ih hf.appL (by omega) ct wM.2.1 h1)
  | @appR β t u u₁ hs ih =>
    intro hf b k N hK cM wM h
    have hst : NormStepAt β (.app t u) (.app t u₁) := .appR hs
    obtain ⟨ct, cu⟩ := Coherent.app_inv cM
    cases h with
    | refl => exact halfProj_refl hst
    | dbl hn h0 h1 => exact dcase hK cM wM hn h0 h1 hf hst
    | app h1 h2 =>
      rw [argLab_parDup h1] at h2
      exact halfProj_appR hs ct cu h1 h2 (ih hf.appR (by omega) cu wM.2.2 h2)
  | @pairL β α a a₁ c hs ih =>
    intro hf b k N hK cM wM h
    have hβ : β ≠ .T := CStep.ne_T (CStep.pairL hs : NormStepAt β _ (.pair α a₁ c))
    obtain ⟨_, ca, _⟩ := cM.pair_inv
    rcases hf.pairL with r | hf
    · exact rootc hβ (.inl (.inl r)) (.inl (.root hβ r)) hK cM wM h
    cases h with
    | refl => exact halfProj_refl (.pairL hs)
    | dbl hn => exact absurd rfl (hn _ _ _)
    | pair h1 h2 => exact halfProj_pairL hs cM h1 h2 (ih hf (by omega) ca wM.2.1 h1)
  | @pairR β α a c c₁ hs ih =>
    intro hf b k N hK cM wM h
    have hβ : β ≠ .T := CStep.ne_T (CStep.pairR hs : NormStepAt β _ (.pair α a c₁))
    obtain ⟨_, _, cc⟩ := cM.pair_inv
    rcases hf.pairR with r | hf
    · exact rootc hβ (.inl (.inl r)) (.inl (.root hβ r)) hK cM wM h
    cases h with
    | refl => exact halfProj_refl (.pairR hs)
    | dbl hn => exact absurd rfl (hn _ _ _)
    | pair h1 h2 => exact halfProj_pairR hs cM h1 h2 (ih hf (by omega) cc wM.2.2 h2)

/-- **½-projectability for `ParDup`, modulo the doubled root `DoubledRoot`**, for a step taken
`Cancel`-first. `hD` is discharged by `PProjection.doubledRoot`. -/
theorem halfProj_parDup (hD : DoubledRoot) {β : Lab} {M P : LTerm} (hs : NormStepAt β M P)
    (hf : CancelFirst β M P) {b : Bool} {k : ℕ} {N : LTerm} (cM : Coherent M) (wM : Wf β M)
    (h : ParDup β b k M N) : HalfProj β M P N :=
  halfProj_parDup_aux hD k hs hf le_rfl cM wM h

/-- `dupReach_of_parDup` with fuel `n` bounding `normWeight .nil N`; by induction on
`(normWeight .nil N, k)` lexicographically. -/
theorem dupReach_of_parDup_aux (hD : DoubledRoot) :
    ∀ (n k : ℕ) {M N : LTerm}, normWeight .nil N ≤ n → Coherent M → Wf .nil M → Coherent N →
      ParDup .nil true k M N → ∀ {MN NN : LTerm}, NormalFormAt .nil M MN →
        NormalFormAt .nil N NN → DupReach MN NN := by
  intro n
  induction n with
  | zero =>
    intro k M N hI
    have := two_le_normWeight N .nil
    omega
  | succ n ihn =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro M N hIN cM wM cN h MN NN hM hN
      by_cases hnf : NormalAt .nil M
      · -- `M` is `NormalAt .nil`: split off one doubling, a `DupNormAt` step
        have eM : M = MN := NormalAt.eq_of_reflTransGen hnf hM.1
        subst eM
        rcases k with _ | j
        · have e := parDup_zero h rfl
          subst e
          exact .of_sim (NormalFormAt.sim_of_coherent (cN) hM hN)
        obtain ⟨M₁, N₁, N₂, j', hj', hs, h1, hn, s, hp⟩ := parDup_split h cM (j := j) rfl
        have c₁ : Coherent M₁ := coherent_dupStep hs cM
        have w₁ : Wf .nil M₁ := wf_parDup h1 wM
        have cN₁ : Coherent N₁ := coherent_of_reflTransGen hn cN
        have cN₂ : Coherent N₂ := (coherent_parDup hp c₁).1
        have hIN₂ : normWeight .nil N₂ ≤ n + 1 := by
          have e := normWeight_eq_of_sim s
          have := normWeight_le_of_reflTransGen hn
          omega
        obtain ⟨M₁N, h₁⟩ := exists_normalFormAt .nil M₁
        obtain ⟨N₂N, h₂⟩ := exists_normalFormAt .nil N₂
        obtain ⟨c, pc, sc⟩ := ihk j' (by omega) hIN₂ c₁ w₁ cN₂ hp h₁ h₂
        obtain ⟨N₁N, h₁'⟩ := exists_normalFormAt .nil N₁
        have t1 : Sim .nil N₂N N₁N :=
          (Sim.equivalence _).symm (nf_sim (cN₁) s h₁' h₂)
        have t2 : Sim .nil N₁N NN :=
          NormalFormAt.sim_of_coherent (cN) ⟨hn.trans h₁'.1, h₁'.2⟩ hN
        have r := DupReach.trans (coherent_of_reflTransGen h₂.1 cN₂) ⟨c, pc, sc⟩
          (.of_sim ((Sim.equivalence _).trans t1 t2))
        obtain ⟨d, pd, sd⟩ := r
        exact ⟨d, .head ⟨M₁, hs, h₁⟩ pd, sd⟩
      · -- a `NormStepAt` step from `M`: ½-projectability, always with a real step below
        simp only [NormalAt, not_not] at hnf
        obtain ⟨P, hs, hf⟩ := exists_cancelFirst hnf
        obtain ⟨O, O', k', hpo, hNO, sO, hcl⟩ := halfProj_parDup hD hs hf cM wM h
        obtain ⟨O'', tg, sO''⟩ := hcl .nil (LabLe.refl _) hs
        have cP' : Coherent P := coherent_of_normStep hs cM
        have wP' : Wf .nil P := wf_reflTransGen_normStep (.single hs) wM
        have cO' : Coherent O' := coherent_of_reflTransGen hNO cN
        have cO : Coherent O := (coherent_parDup hpo cP').1
        have eIO : normWeight .nil O = normWeight .nil O' := (normWeight_eq_of_sim sO).symm
        have eIO'' : normWeight .nil O'' = normWeight .nil O' := normWeight_eq_of_sim sO''
        have hlt := normWeight_lt_of_transGen tg
        obtain ⟨P'N, hP'⟩ := exists_normalFormAt .nil P
        obtain ⟨ON, hO⟩ := exists_normalFormAt .nil O
        obtain ⟨O'N, hO'⟩ := exists_normalFormAt .nil O'
        have r1 : DupReach P'N ON := ihn k' (by omega) cP' wP' cO hpo hP' hO
        have s1 : Sim .nil MN P'N :=
          NormalFormAt.sim_of_coherent (cM) hM ⟨ReflTransGen.head hs hP'.1, hP'.2⟩
        have s2 : Sim .nil O'N ON := nf_sim (cO') sO hO' hO
        have s3 : Sim .nil NN O'N :=
          NormalFormAt.sim_of_coherent (cN) hN ⟨hNO.trans hO'.1, hO'.2⟩
        have s4 : Sim .nil ON NN :=
          (Sim.equivalence _).symm ((Sim.equivalence _).trans s3 s2)
        have gP : Coherent P'N := coherent_of_reflTransGen hP'.1 cP'
        have gO : Coherent ON := coherent_of_reflTransGen hO.1 cO
        exact DupReach.trans gP (.of_sim s1) (DupReach.trans gO r1 (.of_sim s4))

/-- A `ParDup .nil true` step from a coherent `Wf` term, read on `NormalFormAt .nil`, is
`DupReach`. `hD` is discharged by `PProjection.doubledRoot`. -/
theorem dupReach_of_parDup (hD : DoubledRoot) {k : ℕ} {M N : LTerm} (cM : Coherent M)
    (wM : Wf .nil M) (cN : Coherent N) (h : ParDup .nil true k M N) {MN NN : LTerm}
    (hM : NormalFormAt .nil M MN) (hN : NormalFormAt .nil N NN) : DupReach MN NN :=
  dupReach_of_parDup_aux hD _ k le_rfl cM wM cN h hM hN

/-- `DupStepReach` from the doubled-root case: a `DupStep` anywhere is first pushed to a block
root. `hD` is discharged by `PProjection.doubledRoot`. -/
theorem dupStepReach_of_doubledRoot (hD : DoubledRoot) : DupStepReach := by
  intro a b aN bN ca wa h haN hbN
  obtain ⟨b', k, -, hb', hp⟩ := pushed_close (pushed h ca)
  have cb : Coherent b := coherent_dupStep h ca
  have cb' : Coherent b' := coherent_of_reflTransGen hb' cb
  obtain ⟨b'N, h'⟩ := exists_normalFormAt .nil b'
  have r := dupReach_of_parDup hD ca wa cb' hp haN h'
  have s : Sim .nil b'N bN :=
    NormalFormAt.sim_of_coherent (cb) ⟨hb'.trans h'.1, h'.2⟩ hbN
  exact DupReach.trans (coherent_of_reflTransGen h'.1 cb') r (.of_sim s)

end PProjection

end SPEta
