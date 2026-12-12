import SPEta.Confluence.Tiling.RawPInduction
import SPEta.Confluence.PChurchRosser.Main

/-!
# `DevNorm` moves along `DupNormSteps`

Main result: `assemblyInv_step`, iterated in `ParPlus.devNorm_dupJoin_of_dupNormSteps`: if `a` is
`Good`, `DevNorm a b` and `a ↠ₚ a'`, then `DevNorm a' b'` with `b ≡ₚ b'` (`↠ₚ` is
`DupNormSteps`, `≡ₚ` is `DupJoin`). The hypotheses `ParSplitNormPath` (normalization of the
source of a `ParSplit true .nil` development) and `SimParSplit` (`SimP .nil` lifts along
`ParSplit true .nil`) are discharged there by `RProjectionPlus.parSplit_normPath` and
`RProjectionPlus.parSplit_sim_of_simP` at `sp := true`. Everything here is at `sp := true`
(`ParSplit` with its split rules).

## The invariant

Along `a = a₀ → a₁ → … → a_n` by `DupNormAt .nil` steps, keep `Good a_k` and

  `AssemblyInv b a_k := ∃ d dN, ParSplit true .nil a_k d ∧ NormalFormAt .nil d dN ∧ DupJoin b dN`.

Below, `↠` is `ReflTransGen (NormStepAt .nil)`.

* start: `d` from `DevNorm a b`, `dN := b`.
* step (`assemblyInv_step`): `a_k → c' ↠ a_{k+1}` (a `DupStep`, then normalization).
  `Confluence.parSplit_dupStep_dupReach` gives `c' ↠ M''`, `ParSplit true .nil M'' d'` and
  `DupReach dN d'N` on normal forms. `ParSplitNormPath` gives a normal form `c` of `M''`,
  `ParSplit true .nil c dc` and `DupReach dcN d'N`. So `DupJoin dN dcN` directly, and
  `DupJoin b dcN` by `dupJoin_trans` (from `PChurchRosser.dupNormSteps_church_rosser` at the
  `Good` term `dN`). Since `Sim .nil c a_{k+1}` (`NormalFormAt.sim_of_coherent`), `SimParSplit`
  moves the development to `a_{k+1}`, and `nf_sim` moves the normal forms.
-/

namespace SPEta

set_option autoImplicit false

namespace Confluence

open LabTerm LTerm LabSys Relation RProjectionPlus RProjection Confluence

/-- The statement of `RProjectionPlus.parSplit_normPath` at `sp := true`: for a `Wf` term `M`
with `ParSplit true .nil M d` (which makes `M` coherent), some normal form `c` of `M` has a
development `dc` whose normal forms reach those of `d` by `DupReach`. -/
def ParSplitNormPath : Prop :=
  ∀ (M : LTerm), Wf .nil M → ∀ {d : LTerm}, ParSplit true .nil M d →
    ∃ c dc, NormalFormAt .nil M c ∧ ParSplit true .nil c dc ∧
      ∀ {dN dcN : LTerm}, NormalFormAt .nil d dN → NormalFormAt .nil dc dcN → DupReach dcN dN

/-- `SimP .nil` lifts along `ParSplit true .nil`, up to `Sim .nil` (the statement of
`RProjectionPlus.parSplit_sim_of_simP` at `sp := true`). -/
def SimParSplit : Prop := ∀ {a c a' : LTerm}, ParSplit true .nil a c → SimP .nil a a' →
    ∃ c', ParSplit true .nil a' c' ∧ Sim .nil c c'

lemma sim_nil_equivalence : Equivalence (Sim .nil) := Sim.equivalence _

lemma good_dupNormSteps {a b : LTerm} (ha : Good a)
    (h : ReflTransGen (DupNormAt .nil) a b) : Good b := by
  induction h with
  | refl => exact ha
  | tail _ s ih => exact good_dupNormAt ih s

/-- `DupJoin` is transitive through a `Good` middle term (by
`PChurchRosser.dupNormSteps_church_rosser`). -/
lemma dupJoin_trans {x y z : LTerm} (hy : Good y) (h1 : Confluence.DupJoin x y)
    (h2 : Confluence.DupJoin y z) : Confluence.DupJoin x z := by
  obtain ⟨h₁, h₂, p1, p2, e12⟩ := h1
  obtain ⟨h₃, h₄, p3, p4, e34⟩ := h2
  obtain ⟨h₅, h₆, p5, p6, e56⟩ := PChurchRosser.dupNormSteps_church_rosser hy p2 p3
  have g2 : Coherent h₂ := coherent_dupNormSteps hy.1 p2
  have g3 : Coherent h₃ := coherent_dupNormSteps hy.1 p3
  obtain ⟨h₇, p7, s57⟩ := dupNormSteps_sim g2 (sim_nil_equivalence.symm e12) p5
  obtain ⟨h₈, p8, s68⟩ := dupNormSteps_sim g3 e34 p6
  exact ⟨h₇, h₈, p1.trans p7, p4.trans p8,
    sim_nil_equivalence.trans (sim_nil_equivalence.symm s57) (sim_nil_equivalence.trans e56 s68)⟩

lemma dupJoin_sim_right {x y y' : LTerm} (hy : Coherent y) (h : Confluence.DupJoin x y)
    (e : Sim .nil y y') : Confluence.DupJoin x y' := by
  obtain ⟨h₁, h₂, p1, p2, e12⟩ := h
  obtain ⟨h₃, p3, s23⟩ := dupNormSteps_sim hy e p2
  exact ⟨h₁, h₃, p1, p3, sim_nil_equivalence.trans e12 s23⟩

/-- The normal form of a `ParSplit true .nil` development of a `Good` term is `Good`. -/
lemma good_nf_of_parSplit {a d dN : LTerm} (ha : Good a) (p : ParSplit true .nil a d)
    (hn : NormalFormAt .nil d dN) : Good dN :=
  ⟨(coherent_of_reflTransGen hn.1 p.coherent.2), hn.2,
    RProjection.wf_reflTransGen_normStep hn.1 (p.wf ha.2.2)⟩

/-- The invariant of the assembly: `a` has a `ParSplit true .nil` development whose normal form
`dN` satisfies `DupJoin b dN`. -/
def AssemblyInv (b a : LTerm) : Prop :=
  ∃ d dN, ParSplit true .nil a d ∧ NormalFormAt .nil d dN ∧ Confluence.DupJoin b dN

/-- **One `DupNormAt .nil` step from a `Good` term keeps `AssemblyInv`**: by
`Confluence.parSplit_dupStep_dupReach`, then `hNormPath`, joined with `dupJoin_trans`. In
`ParPlus.devNorm_dupJoin_of_dupNormSteps`, `hNormPath` and `hSimPar` are discharged by
`RProjectionPlus.parSplit_normPath` and `RProjectionPlus.parSplit_sim_of_simP`. -/
theorem assemblyInv_step (hNormPath : ParSplitNormPath) (hSimPar : SimParSplit) {b a a' : LTerm}
    (ha : Good a) (hi : AssemblyInv b a) (hp : DupNormAt .nil a a') : AssemblyInv b a' := by
  obtain ⟨d, dN, pd, hdN, eq⟩ := hi
  obtain ⟨c', hc', hn'⟩ := hp
  obtain ⟨M'', d', n, wM'', p', reach⟩ := Confluence.parSplit_dupStep_dupReach pd ha.2.2 hc'
  obtain ⟨c, dc, hc, pc, pr⟩ := hNormPath M'' wM'' p'
  have gc' : Coherent c' := (coherent_dupStep hc' pd.coherent.1)
  have e : Sim .nil c a' := NormalFormAt.sim_of_coherent gc' ⟨n.trans hc.1, hc.2⟩ hn'
  obtain ⟨e', pe, se⟩ : ∃ e', ParSplit true .nil a' e' ∧ Sim .nil dc e' := by
    rcases e with rfl | e
    · exact ⟨dc, pc, .inl rfl⟩
    · exact hSimPar pc e
  obtain ⟨d'N, hd'N⟩ := exists_normalFormAt .nil d'
  obtain ⟨dcN, hdcN⟩ := exists_normalFormAt .nil dc
  obtain ⟨eN, heN⟩ := exists_normalFormAt .nil e'
  obtain ⟨x, px, sx⟩ := reach hdN hd'N
  obtain ⟨y, py, sy⟩ := pr hd'N hdcN
  have q1 : Confluence.DupJoin dN dcN :=
      ⟨x, y, px, py, sim_nil_equivalence.trans sx (sim_nil_equivalence.symm sy)⟩
  have q2 := dupJoin_trans (good_nf_of_parSplit ha pd hdN) eq q1
  have sN : Sim .nil dcN eN := nf_sim (pc.coherent.2) se hdcN heN
  exact ⟨e', eN, pe, heN, dupJoin_sim_right ((coherent_of_reflTransGen hdcN.1 pc.coherent.2)) q2 sN⟩

end Confluence

end SPEta
