import SPEta.PProjection.Main
import SPEta.PProjection.DoubledRoot

/-!
# `ParDup` commutes with normalization

A helper of `PChurchRosser.dupNormSteps_church_rosser`.

`parDup_normPath`: from a `Coherent`, `Wf` term `M` with `ParDup .nil true k M N`, and any
`NormalFormAt .nil M MN`, there is `ParDup .nil true k' MN O` with `N ↠ N' ~ O`
(`ReflTransGen (NormStepAt .nil)`, then `Sim .nil`). By induction on `LabSys.normWeight .nil M`,
taking each step `Cancel`-first (`exists_cancelFirst`) and using the first three components of
`PProjection.halfProj_parDup PProjection.doubledRoot` (½-projectability, `HalfProj`) and
`parDup_sim` / `sim_reflTransGen` to thread `Sim` (the same moves as the second branch of
`dupReach_of_parDup`).
-/

namespace SPEta

set_option autoImplicit false

namespace PChurchRosser

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

/-- `parDup_normPath` with fuel `n` bounding `normWeight .nil M`. -/
theorem parDup_normPath_aux : ∀ (n : ℕ) {M : LTerm}, normWeight .nil M ≤ n → Coherent M →
    Wf .nil M → ∀ {k : ℕ} {N : LTerm}, ParDup .nil true k M N → ∀ {MN : LTerm},
      NormalFormAt .nil M MN →
        ∃ O N' k', ParDup .nil true k' MN O ∧ ReflTransGen (NormStepAt .nil) N N' ∧
          Sim .nil N' O := by
  intro n
  induction n with
  | zero =>
    intro M hI
    have := two_le_normWeight M .nil
    omega
  | succ n ih =>
    intro M hI cM wM k N h MN hM
    by_cases hnf : NormalAt .nil M
    · have e : M = MN := NormalAt.eq_of_reflTransGen hnf hM.1
      subst e
      exact ⟨N, N, k, h, .refl, .inl rfl⟩
    · simp only [NormalAt, not_not] at hnf
      obtain ⟨P, hs, hf⟩ := exists_cancelFirst hnf
      obtain ⟨O, N', k', hpo, hNN, sNO, -⟩ :=
        halfProj_parDup PProjection.doubledRoot hs hf cM wM h
      have cP' : Coherent P := coherent_of_normStep hs cM
      have wP' : Wf .nil P := wf_reflTransGen_normStep (.single hs) wM
      obtain ⟨P'N, hP'⟩ := exists_normalFormAt .nil P
      have hlt : normWeight .nil P < normWeight .nil M := normWeight_lt_of_transGen (.single hs)
      obtain ⟨O₂, O', k'', p2, n2, s2⟩ := ih (by omega) cP' wP' hpo hP'
      have sM : Sim .nil MN P'N := NormalFormAt.sim_of_coherent (cM) hM
        ⟨ReflTransGen.head hs hP'.1, hP'.2⟩
      obtain ⟨O₃, p3, s3⟩ := parDup_sim p2 sM
      obtain ⟨b', hb', sb'⟩ := sim_reflTransGen ((Sim.equivalence _).symm sNO) n2
      exact ⟨O₃, b', k'', p3, hNN.trans hb',
        (Sim.equivalence _).trans ((Sim.equivalence _).symm sb')
          ((Sim.equivalence _).trans s2 ((Sim.equivalence _).symm s3))⟩

/-- A `ParDup .nil true` step is carried to the normal form `MN` of its source: `MN` has a
`ParDup` reduct `O` with `N ↠ N' ~ O`. -/
theorem parDup_normPath {M : LTerm} (cM : Coherent M) (wM : Wf .nil M) {k : ℕ} {N : LTerm}
    (h : ParDup .nil true k M N) {MN : LTerm} (hM : NormalFormAt .nil M MN) :
    ∃ O N' k', ParDup .nil true k' MN O ∧ ReflTransGen (NormStepAt .nil) N N' ∧
      Sim .nil N' O :=
  parDup_normPath_aux _ le_rfl cM wM h hM

end PChurchRosser

end SPEta
