import SPEta.RProjection.WfInvariant

/-!
# `transGen_of`: one `NormStepAt` step followed by a path

`transGen_of` is used for the well-founded induction on `NormStepAt .nil` (`normStep_wellFounded`).
In this file `→N` is `NormStepAt .nil` and `→N*` its reflexive-transitive closure.
-/

namespace SPEta

namespace RProjection

open LabTerm LTerm LabSys LabRename RProjection Relation

/-- `M →N M₁ →N* M''` relates `M''` to `M` in the transitive closure of the flipped
`NormStepAt .nil`. -/
lemma transGen_of {M M₁ M'' : LTerm} (h : NormStepAt .nil M M₁)
    (n : ReflTransGen (NormStepAt .nil) M₁ M'') :
    TransGen (fun t' t => NormStepAt .nil t t') M'' M := by
  induction n with
  | refl => exact .single h
  | tail _ hbc ih => exact .head hbc ih

end RProjection

end SPEta
