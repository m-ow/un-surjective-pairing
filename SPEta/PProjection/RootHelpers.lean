import SPEta.PProjection.LabelHelpers

/-!
# Root helpers

`comp_le_of_pre` and `fv_sub_openTerm`, used by `PProjection.RootCases` and
`PProjection.CopyToolbox`.
-/

namespace SPEta

namespace PProjection

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

lemma comp_le_of_pre {β : Lab} (hβ : β ≠ .T) {α : List Bool} {i : Bool}
    (hi : Pre (α ++ [i]) β) : LabLe (compLab α i β) β := by
  simp only [LabTerm.compLab, hβ, ite_false]
  exact .inr ⟨by simp, fun γ hγ => pre_of_prefix hγ hi⟩

/-! ## Free variables under opening -/

lemma fv_sub_openTerm : ∀ (t : LTerm) (k : ℕ) (u : LTerm) (x : ℕ), x ∈ LTerm.fv t →
    x ∈ LTerm.fv (LTerm.openRec k u t)
  | .bvar _, _, _, _, h => by simp [LTerm.fv] at h
  | .fvar _, _, _, _, h => h
  | .D, _, _, _, h | .F, _, _, _, h | .S, _, _, _, h => by simp [LTerm.fv] at h
  | .abs t, k, u, x, h => fv_sub_openTerm t (k + 1) u x h
  | .app t s, k, u, x, h => by
    simp only [LTerm.fv, LTerm.openRec, Finset.mem_union] at h ⊢
    exact h.imp (fv_sub_openTerm t k u x) (fv_sub_openTerm s k u x)
  | .pair _ a b, k, u, x, h => by
    simp only [LTerm.fv, LTerm.openRec, Finset.mem_union] at h ⊢
    exact h.imp (fv_sub_openTerm a k u x) (fv_sub_openTerm b k u x)

end PProjection

end SPEta
