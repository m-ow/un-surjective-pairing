import SPEta.Confluence.ParPlus.Diamond
import SPEta.RProjectionPlus.Main
import SPEta.PProjection.Result
import SPEta.Confluence.Invariant

/-!
# Two `DevNorm` steps join by `DupDev`

`DevNorm` is a `ParSplit true .nil` development, then normalization. `DupDev` is
`ReflTransGen (DupNormAt .nil)`, then `DevNorm`, then `DupReach`. From a `Good` term, two
`DevNorm` steps are joined by `DupDev` up to `Sim .nil` (`devNorm_diamond_sim`).

`parSplit_diamond` gives, on each side, a `Wf` chain `dᵢ ↠ gᵢ` (`RProjectionPlus.Chain`) and a
`ParSplit true` step `gᵢ ⇉ yᵢ`, with `Sim .nil y₁ y₂`. The chain is read on normal forms by the
bridge `PProjection.dupReach_of_bridgeCatchesUp` (with `PProjection.dupStepReach`); the
`ParSplit` step by `RProjectionPlus.parSplit_normPath`, then moved along `Sim .nil`
(`RProjectionPlus.simP_parSplit`, in `devNorm_sim`).
-/

namespace SPEta

set_option autoImplicit false

namespace ParPlus

open LabTerm LTerm LabSys RProjectionPlus Relation RProjection Confluence

/-- A `ParSplit true .nil` development, then normalization. -/
def DevNorm (a b : LTerm) : Prop := ∃ d, ParSplit true .nil a d ∧ NormalFormAt .nil d b

/-- `ReflTransGen (DupNormAt .nil)`, then a `DevNorm` step, then `DupReach` (again
`ReflTransGen (DupNormAt .nil)`, then `Sim .nil`). -/
def DupDev (a b : LTerm) : Prop :=
  ∃ a₁ a₂, ReflTransGen (DupNormAt .nil) a a₁ ∧ DevNorm a₁ a₂ ∧ DupReach a₂ b

/-- `Sim .nil` lifts along `DevNorm`. -/
theorem devNorm_sim {a a' b : LTerm} (hs : Sim .nil a a') (h : DevNorm a b) :
    ∃ b', DevNorm a' b' ∧ Sim .nil b b' := by
  rcases hs with rfl | hs
  · exact ⟨b, h, .inl rfl⟩
  obtain ⟨d, hd, hn⟩ := h
  obtain ⟨d', hd', e, -⟩ := RProjectionPlus.simP_parSplit hd hs
  obtain ⟨b', hb'⟩ := exists_normalFormAt .nil d'
  exact ⟨b', ⟨d', hd', hb'⟩, nf_sim hd.cc.2.1 e hn hb'⟩

/-- One side: a `Wf` chain `Chain .nil ℓh d g` and `ParSplit true .nil g y` give `DupDev dN yN`
on the normal forms. -/
theorem dupDev_nf_of_chain_parSplit {ℓh : Lab} {d g y dN yN : LTerm} (cd : Coherent d)
    (hc : Chain .nil ℓh d g) (hp : ParSplit true .nil g y) (hdN : NormalFormAt .nil d dN)
    (hyN : NormalFormAt .nil y yN) : DupDev dN yN := by
  have cg : Coherent g := hc.coherent cd
  obtain ⟨gN, hgN⟩ := exists_normalFormAt .nil g
  obtain ⟨b₀, pb, sb⟩ : DupReach dN gN :=
    PProjection.dupReach_of_bridgeCatchesUp PProjection.dupStepReach
      (chainCatchesUp_bridgeCatchesUp ⟨g, .refl, hc⟩ cd) cg cd hgN hdN
  obtain ⟨c, dc, hc', pc, pr⟩ := RProjectionPlus.parSplit_normPath g hc.last.1 hp
  obtain ⟨dcN, hdcN⟩ := exists_normalFormAt .nil dc
  have s : Sim .nil b₀ c := (Sim.equivalence _).trans sb (NormalFormAt.sim_of_coherent cg hgN hc')
  obtain ⟨b₂, o, s2⟩ := devNorm_sim ((Sim.equivalence _).symm s) ⟨dc, pc, hdcN⟩
  exact ⟨b₀, b₂, pb, o, DupReach.trans (coherent_of_reflTransGen hdcN.1 pc.cc.2.1)
    (.of_sim ((Sim.equivalence _).symm s2)) (pr hyN hdcN)⟩

/-- From a `Good` term, two `DevNorm` steps are joined by `DupDev` up to `Sim .nil`. -/
theorem devNorm_diamond_sim {e b c : LTerm} (he : Good e) (hb : DevNorm e b) (hc : DevNorm e c) :
    ∃ x y, DupDev b x ∧ DupDev c y ∧ Sim .nil x y := by
  obtain ⟨ce, -, we⟩ := he
  obtain ⟨d₁, p1, n1⟩ := hb
  obtain ⟨d₂, p2, n2⟩ := hc
  obtain ⟨y₁, y₂, ⟨g₁, k1, q1⟩, ⟨g₂, k2, q2⟩, s⟩ := parSplit_diamond ce we p1 p2
  obtain ⟨y₁N, h1⟩ := exists_normalFormAt .nil y₁
  obtain ⟨y₂N, h2⟩ := exists_normalFormAt .nil y₂
  exact ⟨y₁N, y₂N, dupDev_nf_of_chain_parSplit p1.cc.2.1 k1 q1 n1 h1,
    dupDev_nf_of_chain_parSplit p2.cc.2.1 k2 q2 n2 h2, nf_sim q1.cc.2.1 s h1 h2⟩

end ParPlus

end SPEta
