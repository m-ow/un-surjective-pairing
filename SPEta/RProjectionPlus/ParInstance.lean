import SPEta.RProjectionPlus.Main

/-!
# `par_normPath`: `LabSys.Par` against `NormStepAt` to the normal form

The commutation is proved once, for `RProjectionPlus.SplitDev` (`RProjectionPlus.normComm`,
`RProjectionPlus.parSplit_normPath`), uniformly in the parameter `sp` of `RProjectionPlus.SplitDev`
that enables the split rules. `LabSys.Par` is `SplitDev` without splits: `RProjectionPlus.of_par`
maps `Par` into `SplitDev sp`, and `RProjectionPlus.to_par` maps `SplitDev false` back to `Par`. So
`par_normPath` is `parSplit_normPath` at `sp := false`.
-/

namespace SPEta

set_option autoImplicit false

namespace RProjectionPlus

open LabTerm LTerm LabSys RProjection

/-- **A development commutes with normalization, up to `DupReach`.** For `M` `Wf` at `.nil` and
`Par .nil M d`, there are a normal form `c` of `M` and `Par .nil c dc` such that every
normal form of `dc` reaches every normal form of `d` by `DupReach`. -/
theorem par_normPath : ∀ (M : LTerm), Wf .nil M →
    ∀ {d : LTerm}, Par .nil M d → ∃ c dc, NormalFormAt .nil M c ∧ Par .nil c dc ∧
      ∀ {dN dcN : LTerm}, NormalFormAt .nil d dN → NormalFormAt .nil dc dcN → DupReach dcN dN := by
  intro M hw d hp
  obtain ⟨c, dc, hc, pc, pr⟩ := RProjectionPlus.parSplit_normPath (sp := false) M hw
      (RProjectionPlus.of_par hp)
  exact ⟨c, dc, hc, RProjectionPlus.to_par pc, pr⟩

end RProjectionPlus

end SPEta
