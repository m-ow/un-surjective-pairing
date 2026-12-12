import SPEta.RProjectionPlus.EtaCases
import SPEta.RProjectionPlus.SplitDevelopment

/-!
# The join relation `ChainParSplit`

`ChainParSplit β ℓh x y`: a `Wf` chain (`RProjectionPlus.Chain`) with head bound `ℓh` from `x`,
then one `ParSplit` step to `y`.

## Main results

* `chainParSplit_app`, `chainParSplit_pair`: congruence under application and pairs;
* `ChainParSplit.of_chain`: a chain in front of a join.
-/

namespace SPEta

set_option autoImplicit false

namespace ParPlus

open LabTerm LTerm LabSys RProjection RProjectionPlus Relation

/-- A `Chain` with head bound `ℓh`, then one `ParSplit sp` step (`sp := false`: one `Par`
step). -/
def ChainParSplit (β ℓh : Lab) (x y : LTerm) (sp : Bool := true) : Prop :=
  ∃ g, Chain β ℓh x g ∧ ParSplit sp β g y

/-- Under application: the head's chain carries the argument's label as head bound. -/
theorem chainParSplit_app {sp : Bool} {β ℓA ℓB : Lab} (hβ : β ≠ .T) {a a' b b' : LTerm}
    (hA : ChainParSplit β ℓA a a' sp) (hB : ChainParSplit ℓA ℓB b b' sp) (ca : Coherent a)
    (cb : Coherent b) : ChainParSplit β .nil (.app a b) (.app a' b') sp := by
  obtain ⟨ga, wa, pa⟩ := hA
  obtain ⟨gb, wb, pb⟩ := hB
  have hle : LabLe ℓA (argLab ga β) := wa.last.2
  have c1 := Chain.appL hβ wa ca cb wb.1.1
  have c2 := Chain.appR hβ (wa.coherent ca) wa.last.1 (wb.mono cb hle) cb
  exact ⟨.app ga gb, c1.trans (c2.weaken (LabLe.nil_le _)), .app hβ pa (pb.mono hle)⟩

/-- Under a pair. -/
theorem chainParSplit_pair {sp : Bool} {β ℓ₁ ℓ₂ : Lab} (hβ : β ≠ .T) {α : List Bool}
    {a a' b b' : LTerm} (hp : Pre α β) (hA : ChainParSplit (compLab α false β) ℓ₁ a a' sp)
    (hB : ChainParSplit (compLab α true β) ℓ₂ b b' sp)
    (c : Coherent (.pair α a b)) : ChainParSplit β .nil (.pair α a b) (.pair α a' b') sp := by
  obtain ⟨ga, wa, pa⟩ := hA
  obtain ⟨gb, wb, pb⟩ := hB
  have g1 := Chain.pairL hβ wa c hp wb.1.1
  have g2 := Chain.pairR hβ wb (g1.coherent c) hp wa.last.1
  have cg := (g1.trans g2).coherent c
  have cv : Conv (erase ga) (erase gb) := cg.pair_inv.1
  have cv' : Conv (erase a') (erase b') := pa.conv.symm.trans (cv.trans pb.conv)
  exact ⟨.pair α ga gb, g1.trans g2, .pair hβ cv cv' pa pb⟩

/-- A chain in front of a join. -/
lemma ChainParSplit.of_chain {sp : Bool} {β ℓh : Lab} {x x' y : LTerm} (c : Chain β ℓh x x')
    (h : ChainParSplit β ℓh x' y sp) : ChainParSplit β ℓh x y sp := by
  obtain ⟨g, w, p⟩ := h
  exact ⟨g, c.trans w, p⟩

end ParPlus

end SPEta
