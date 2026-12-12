import SPEta.RProjection.ToPSteps

/-!
# The statement `DupStepReach`

`DupStepReach`: from a coherent `Wf` term, one `DupStep` step, read on `NormalFormAt .nil`, is
`DupReach` (`ReflTransGen (DupNormAt .nil)`, then `Sim .nil`). It is proved as
`PProjection.dupStepReach` in `PProjection.Result`. Here also:

* `nonpair_rn`, `dupStep_lc`;
* `normWeight_lt_of_transGen`, `normWeight_le_of_reflTransGen`: `normWeight` along
  `NormStepAt .nil`.
-/

namespace SPEta

namespace PProjection

open LabTerm LTerm LabSys LabRename RProjection Relation

lemma nonpair_rn {z y : ℕ} {t : LTerm} (hn : ∀ γ a b, t ≠ .pair γ a b) :
    ∀ γ a b, rn z y t ≠ .pair γ a b := by
  intro γ a b e
  cases t with
  | fvar w => by_cases h : w = z <;> simp [rn, h] at e
  | pair => exact hn _ _ _ rfl
  | _ => simp [rn] at e

lemma dupStep_lc {β : Lab} {t t' : LTerm} (h : CStep DupStep β t t') (ht : t.lc) : t'.lc :=
  cStep_lc (fun _ _ _ h ht => by cases h; exact .pair _ ht ht) h ht

/-! ## `normWeight` along `NormStepAt .nil`, and `DupStepReach` -/

lemma normWeight_lt_of_transGen {a b : LTerm} (h : TransGen (NormStepAt .nil) a b) :
    normWeight .nil b < normWeight .nil a := by
  induction h with
  | single h => exact normWeight_lt_of_normStep h
  | tail _ h ih => exact lt_trans (normWeight_lt_of_normStep h) ih

lemma normWeight_le_of_reflTransGen {a b : LTerm} (h : ReflTransGen (NormStepAt .nil) a b) :
    normWeight .nil b ≤ normWeight .nil a := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact le_trans (normWeight_lt_of_normStep h).le ih

/-- A `DupStep` step from a coherent `Wf` term, read on `NormalFormAt .nil`, is `DupReach`. -/
def DupStepReach : Prop := ∀ {a b aN bN : LTerm}, Coherent a → Wf .nil a → CStep DupStep .nil a b →
    NormalFormAt .nil a aN → NormalFormAt .nil b bN → DupReach aN bN

end PProjection

end SPEta
