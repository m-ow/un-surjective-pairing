import SPEta.Confluence.PChurchRosser.CommuteN
import SPEta.Confluence.PChurchRosser.Diamond
import SPEta.Confluence.Invariant

/-!
# `DupNormSteps` is Church–Rosser up to `Sim .nil` on `Good` terms

Main result: `dupNormSteps_church_rosser`, from the one-step relation

  `ParDupNormStep a b := Good a ∧ ∃ k N, ParDup .nil true k a N ∧`
  `  ∃ bN, NormalFormAt .nil N bN ∧ Sim .nil bN b`

(a `ParDup` step, then normalization, then `Sim .nil`):

* `DupNormAt .nil ⊆ ParDupNormStep` on `Good` terms (`parDupNormStep_of_dupNormAt`) and
  `ParDupNormStep ⊆ DupReach` (`parDupNormStep_dupReach`);
* `ParDupNormStep` has the diamond (`parDupNormStep_diamond`), from
  `PChurchRosser.parDupDiamond_of_parDup` and `PChurchRosser.parDup_normPath`;
* `Relation.church_rosser` on `ParDupNormStep`, then `ReflTransGen ParDupNormStep ⊆ DupReach`
  gives `DupJoin`.
-/

namespace SPEta

set_option autoImplicit false

namespace PChurchRosser

open LabTerm LTerm LabSys LabRename RProjection PProjection Confluence Relation

/-- From a `Good` term, one `ParDup .nil true` step, then normalization, up to `Sim .nil` on the
target. -/
def ParDupNormStep (a b : LTerm) : Prop :=
  Good a ∧ ∃ k N, ParDup .nil true k a N ∧ ∃ bN, NormalFormAt .nil N bN ∧ Sim .nil bN b

lemma parDupNormStep_of_dupNormAt {a b : LTerm} (ha : Good a)
    (h : DupNormAt .nil a b) : ParDupNormStep a b := by
  obtain ⟨c, hc, hn⟩ := h
  have ca : Coherent a := ha.1
  obtain ⟨b', k, -, hb', hp⟩ := pushed_close (pushed hc ca)
  have cc : Coherent c := coherent_dupStep hc ca
  obtain ⟨b'N, h'⟩ := exists_normalFormAt .nil b'
  exact ⟨ha, k, b', hp, b'N, h',
    NormalFormAt.sim_of_coherent (cc) ⟨hb'.trans h'.1, h'.2⟩ hn⟩

lemma good_of_normalFormAt {N bN : LTerm} (cN : Coherent N) (wN : Wf .nil N)
    (h : NormalFormAt .nil N bN) : Good bN :=
  ⟨coherent_of_reflTransGen h.1 cN, h.2, wf_reflTransGen_normStep h.1 wN⟩

lemma parDupNormStep_good {a b : LTerm} (h : ParDupNormStep a b) : Good b := by
  obtain ⟨ha, k, N, hp, bN, hN, s⟩ := h
  have ca : Coherent a := ha.1
  exact good_sim (good_of_normalFormAt (coherent_parDup hp ca).1 (wf_parDup hp ha.2.2) hN) s

lemma parDupNormStep_dupReach {a b : LTerm} (h : ParDupNormStep a b) : DupReach a b := by
  obtain ⟨ha, k, N, hp, bN, hN, s⟩ := h
  have ca : Coherent a := ha.1
  obtain ⟨x, px, sx⟩ := dupReach_of_parDup PProjection.doubledRoot ca ha.2.2
      (coherent_parDup hp ca).1 hp ⟨.refl, ha.2.1⟩ hN
  exact ⟨x, px, (Sim.equivalence _).trans sx s⟩

/-- **The diamond of `ParDupNormStep`** (exact; `Sim .nil` is inside `ParDupNormStep`). -/
theorem parDupNormStep_diamond {a b₁ b₂ : LTerm} (h1 : ParDupNormStep a b₁)
    (h2 : ParDupNormStep a b₂) : ∃ d, ParDupNormStep b₁ d ∧ ParDupNormStep b₂ d := by
  have g1 := parDupNormStep_good h1
  have g2 := parDupNormStep_good h2
  obtain ⟨ha, k₁, N₁, p₁, b₁N, h₁N, s₁⟩ := h1
  obtain ⟨-, k₂, N₂, p₂, b₂N, h₂N, s₂⟩ := h2
  have ca : Coherent a := ha.1
  have cN₁ : Coherent N₁ := (coherent_parDup p₁ ca).1
  have cN₂ : Coherent N₂ := (coherent_parDup p₂ ca).1
  have wN₁ : Wf .nil N₁ := wf_parDup p₁ ha.2.2
  have wN₂ : Wf .nil N₂ := wf_parDup p₂ ha.2.2
  obtain ⟨E₁, E₂, j₁, j₂, q₁, q₂, nj⟩ := parDupDiamond_of_parDup _ p₁ p₂ le_rfl ca
  obtain ⟨O₁, E₁', k₁', r₁, e₁, t₁⟩ := parDup_normPath cN₁ wN₁ q₁ h₁N
  obtain ⟨O₂, E₂', k₂', r₂, e₂, t₂⟩ := parDup_normPath cN₂ wN₂ q₂ h₂N
  obtain ⟨U₁, u₁, v₁⟩ := parDup_sim r₁ ((Sim.equivalence _).symm s₁)
  obtain ⟨U₂, u₂, v₂⟩ := parDup_sim r₂ ((Sim.equivalence _).symm s₂)
  have cb₁N : Coherent b₁N := (good_of_normalFormAt cN₁ wN₁ h₁N).1
  have cb₂N : Coherent b₂N := (good_of_normalFormAt cN₂ wN₂ h₂N).1
  have cb₁ : Coherent b₁ := g1.1
  have cb₂ : Coherent b₂ := g2.1
  have cO₁ : Coherent O₁ := (coherent_parDup r₁ cb₁N).1
  have cO₂ : Coherent O₂ := (coherent_parDup r₂ cb₂N).1
  have cU₁ : Coherent U₁ := (coherent_parDup u₁ cb₁).1
  have cU₂ : Coherent U₂ := (coherent_parDup u₂ cb₂).1
  have cE₁ : Coherent E₁ := (coherent_parDup q₁ cN₁).1
  have cE₂ : Coherent E₂ := (coherent_parDup q₂ cN₂).1
  have n1 : NormJoin .nil E₁ O₁ := ⟨E₁', O₁, e₁, .refl, t₁⟩
  have n2 : NormJoin .nil E₂ O₂ := ⟨E₂', O₂, e₂, .refl, t₂⟩
  have nU : NormJoin .nil U₁ U₂ :=
    NormJoin.trans cO₁ (NormJoin.of_sim v₁) (NormJoin.trans cE₁ n1.symm (NormJoin.trans cE₂ nj
      (NormJoin.trans cO₂ n2 (NormJoin.of_sim ((Sim.equivalence _).symm v₂)))))
  obtain ⟨d, hd⟩ := exists_normalFormAt .nil U₁
  obtain ⟨d₂, hd₂⟩ := exists_normalFormAt .nil U₂
  refine ⟨d, ⟨g1, _, U₁, u₁, d, hd, .inl rfl⟩, ⟨g2, _, U₂, u₂, d₂, hd₂, ?_⟩⟩
  exact (Sim.equivalence _).symm (NormJoin.nf cU₁ cU₂ nU hd hd₂)

lemma reflTransGen_parDupNormStep_good {a b : LTerm} (ha : Good a)
    (h : ReflTransGen ParDupNormStep a b) :
    Good b := by
  induction h with
  | refl => exact ha
  | tail _ h _ => exact parDupNormStep_good h

lemma dupNormSteps_parDupNormStep {a b : LTerm} (ha : Good a)
    (h : ReflTransGen (DupNormAt .nil) a b) :
    ReflTransGen ParDupNormStep a b := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail
                     (parDupNormStep_of_dupNormAt (reflTransGen_parDupNormStep_good ha ih) h)

lemma reflTransGen_parDupNormStep_dupReach {a b : LTerm} (ha : Good a)
    (h : ReflTransGen ParDupNormStep a b) :
    DupReach a b := by
  induction h with
  | refl => exact .of_sim (.inl rfl)
  | @tail b c hab hbc ih =>
    exact DupReach.trans (reflTransGen_parDupNormStep_good ha hab).1 ih
        (parDupNormStep_dupReach hbc)

open Confluence in
/-- **`DupNormSteps` is Church–Rosser up to `Sim .nil`** on `Good` terms: if `M ↠ₚ N` and
`M ↠ₚ P`, then `N ≡ₚ P`, that is, `N` and `P` have `DupNormSteps`-reducts related by `Sim .nil`. -/
theorem dupNormSteps_church_rosser {M N P : LTerm} (hM : Good M) (hN : M ↠ₚ N)
    (hP : M ↠ₚ P) : N ≡ₚ P := by
  have ha' : Good M := hM
  have hb := hN
  have hc := hP
  have sb := dupNormSteps_parDupNormStep ha' hb
  have sc := dupNormSteps_parDupNormStep ha' hc
  obtain ⟨d, hbd, hcd⟩ := Relation.church_rosser
    (fun x y z h1 h2 => by
      obtain ⟨d, d1, d2⟩ := parDupNormStep_diamond h1 h2
      exact ⟨d, .single d1, .single d2⟩) sb sc
  obtain ⟨x, px, sx⟩ := reflTransGen_parDupNormStep_dupReach
      (reflTransGen_parDupNormStep_good ha' sb) hbd
  obtain ⟨y, py, sy⟩ := reflTransGen_parDupNormStep_dupReach
      (reflTransGen_parDupNormStep_good ha' sc) hcd
  exact ⟨x, y, px, py, (Sim.equivalence _).trans sx ((Sim.equivalence _).symm sy)⟩

end PChurchRosser

end SPEta
