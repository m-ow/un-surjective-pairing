import SPEta.RProjection.ToPSteps
import SPEta.Labelled.AsInterface
import SPEta.RProjectionPlus.SimAndXTrees

/-!
# The invariant `Good`, `DupNormSteps` and `DupJoin`

`Good a := Coherent a ∧ NormalAt .nil a ∧ Wf .nil a` is kept by a `DupNormAt .nil` step (a
`DupStep`, then `NormStepAt .nil` to normal form; `good_dupNormAt`, by `RProjection.wf_dupStep_nf`)
and by `Sim .nil` (`good_sim`, by `LabSys.Sim.wf`). `DupNormSteps` (written `↠ₚ`) is
`ReflTransGen (DupNormAt .nil)`, and `DupJoin` (written `≡ₚ`) relates two terms with
`DupNormSteps`-reducts related by `Sim .nil`.
-/

namespace SPEta

set_option autoImplicit false

namespace Confluence

open LabTerm LTerm LabSys Relation

/-- The invariant: `Coherent`, `NormalAt .nil` and `Wf .nil`. -/
def Good (a : LTerm) : Prop := Coherent a ∧ NormalAt .nil a ∧ Wf .nil a

/-- `↠ₚ`: `DupNormAt .nil` steps, each a `DupStep` followed by normalization. -/
abbrev DupNormSteps : LTerm → LTerm → Prop := ReflTransGen (RProjection.DupNormAt .nil)

/-- `≡ₚ`: `DupNormSteps`-reducts related by `Sim .nil`. -/
def DupJoin (x y : LTerm) : Prop := ∃ h h', DupNormSteps x h ∧ DupNormSteps y h' ∧ Sim .nil h h'

/-! ## Notation

Scoped to `Confluence`: `M ↠ₚ N` (`DupNormSteps`) and `M ≡ₚ N` (`DupJoin`). `M ∼ N`
(`Sim .nil`) is scoped to `LabSys` (`SPEta.Labelled.System`). -/

@[inherit_doc DupNormSteps]
scoped infix:50 " ↠ₚ " => DupNormSteps
@[inherit_doc DupJoin]
scoped infix:50 " ≡ₚ " => DupJoin

/-- A `DupNormAt .nil` step (a `DupStep`, then normalization) keeps `Good`. -/
lemma good_dupNormAt {a b : LTerm} (ha : Good a)
    (h : RProjection.DupNormAt .nil a b) : Good b := by
  obtain ⟨c, hc, hn⟩ := h
  exact ⟨coherent_of_reflTransGen hn.1 (coherent_dupStep hc ha.1), hn.2,
    RProjection.wf_dupStep_nf ha.1 ha.2.2 hc hn⟩

lemma good_sim {a b : LTerm} (ha : Good a) (e : Sim .nil a b) : Good b :=
  ⟨ha.1.sim e, LabSys.normalAt_sim ha.2.1 e, e.wf ha.2.2⟩

end Confluence

end SPEta
