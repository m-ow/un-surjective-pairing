import SPEta.RProjection.EtaCases

/-!
# From `CatchesUp` to `DupReach` between normal forms

`CatchesUp .nil d d'` gives `d ↠N e` and `d' ↠ e` by `MoveAll .nil`. The confluence argument needs
`DupReach` between the normal forms: `d'^N ↠p c ~ d^N`, where `↠p` is
`ReflTransGen (DupNormAt .nil)` (a `DupStep`, then `NormStepAt` to normal form).

In this file `~` is `Sim .nil`, `↠N` is `ReflTransGen (NormStepAt .nil)`, and `a^N` is a normal form
of `a`.

Per step of `MoveAll`:

* `NormStepAt`: the normal form is unchanged up to `~` (`normStep_row`, by
  `NormalFormAt.sim_of_coherent`);
* `SimP`: likewise (`sim_row`, by `LabSys.nf_sim`);
* `DupStep`: `PProjection.dupStepReach` (`DupStepReach`);
* `DupPair` from a `Wf` term: reduced to the three above by `RProjectionPlus.dupPair_expand`.

## Main results

* `dupNormAt_sim`, `dupNormSteps_sim`: `DupNormAt` steps are matched across `~`;
* `DupReach.trans`: `DupReach` is transitive through a `Coherent` middle term.
-/

namespace SPEta

set_option autoImplicit false

namespace RProjection

open LabTerm LTerm LabSys LabRename RProjection Relation

/-! ## `DupNormAt` and reachability modulo `~` -/

/-- One `DupStep` in context, then `NormStepAt β` to normal form. -/
def DupNormAt (β : Lab) (a b : LTerm) : Prop := ∃ c, CStep DupStep β a c ∧ NormalFormAt β c b

/-- `a ↠p c ~ b`: `DupNormAt .nil` steps, then `~`. -/
def DupReach (a b : LTerm) : Prop := ∃ c, ReflTransGen (DupNormAt .nil) a c ∧ Sim .nil c b

/-- `DupNormAt` keeps `Coherent`. -/
lemma coherent_dupNormAt {a b : LTerm} (ha : Coherent a) (h : DupNormAt .nil a b) : Coherent b := by
  obtain ⟨c, hc, hn⟩ := h
  exact coherent_of_reflTransGen hn.1 (coherent_dupStep hc ha)

lemma coherent_dupNormSteps {a b : LTerm} (ha : Coherent a)
    (h : ReflTransGen (DupNormAt .nil) a b) :
    Coherent b := by
  induction h with
  | refl => exact ha
  | tail _ h ih => exact coherent_dupNormAt ih h

/-- One `DupNormAt` step is matched across `~`. -/
theorem dupNormAt_sim {a a' b : LTerm} (ha : Coherent a) (hs : Sim .nil a a')
    (h : DupNormAt .nil a b) :
    ∃ b', DupNormAt .nil a' b' ∧ Sim .nil b b' := by
  rcases hs with rfl | hs
  · exact ⟨b, h, .inl rfl⟩
  obtain ⟨c, hc, hn⟩ := h
  have hA := ha
  obtain ⟨c', hc', H⟩ := dupStep_sim hc hs
  obtain ⟨d, d', hd, hd', hsd⟩ := topOrHeadCase_sim hs H
  obtain ⟨b', hb'⟩ := exists_normalFormAt .nil c'
  refine ⟨b', ⟨c', hc', hb'⟩, ?_⟩
  have hcG : Coherent c := (coherent_dupStep hc hA)
  have hc'G : Coherent c' := (coherent_dupStep hc' hs.coherent.2)
  obtain ⟨e, he⟩ := exists_normalFormAt .nil d
  obtain ⟨e', he'⟩ := exists_normalFormAt .nil d'
  have s1 : Sim .nil b e := NormalFormAt.sim_of_coherent hcG hn ⟨hd.trans he.1, he.2⟩
  have s2 : Sim .nil e e' := nf_sim (coherent_of_reflTransGen hd hcG) (.inr hsd) he he'
  have s3 : Sim .nil e' b' := NormalFormAt.sim_of_coherent hc'G ⟨hd'.trans he'.1, he'.2⟩ hb'
  exact (Sim.equivalence _).trans s1 ((Sim.equivalence _).trans s2 s3)

/-- `DupNormAt` paths are matched across `~`. -/
theorem dupNormSteps_sim {a a' b : LTerm} (ha : Coherent a) (hs : Sim .nil a a')
    (h : ReflTransGen (DupNormAt .nil) a b) :
    ∃ b', ReflTransGen (DupNormAt .nil) a' b' ∧ Sim .nil b b' := by
  induction h with
  | refl => exact ⟨a', .refl, hs⟩
  | @tail b₁ b₂ hab hbc ih =>
    obtain ⟨b₁', h1, s1⟩ := ih
    have hg : Coherent b₁ := coherent_dupNormSteps ha hab
    obtain ⟨b₂', h2, s2⟩ := dupNormAt_sim hg s1 hbc
    exact ⟨b₂', h1.tail h2, s2⟩

lemma DupReach.of_sim {a b : LTerm} (h : Sim .nil a b) : DupReach a b := ⟨a, .refl, h⟩

/-- `DupReach` is transitive through a `Coherent` middle term. -/
theorem DupReach.trans {a b c : LTerm} (hb : Coherent b) (h1 : DupReach a b)
    (h2 : DupReach b c) : DupReach a c := by
  obtain ⟨x, p1, s1⟩ := h1
  obtain ⟨y, p2, s2⟩ := h2
  obtain ⟨y', p3, s3⟩ := dupNormSteps_sim hb ((Sim.equivalence _).symm s1) p2
  exact ⟨y', p1.trans p3, (Sim.equivalence _).trans ((Sim.equivalence _).symm s3) s2⟩

/-! ## `NormStepAt` and `SimP` steps between normal forms -/

/-- A `NormStepAt` step gives `DupReach` between the normal forms (they are related by `~`). -/
lemma normStep_row {b c bN cN : LTerm} (hb : Coherent b) (h : NormStepAt .nil b c)
    (hbN : NormalFormAt .nil b bN) (hcN : NormalFormAt .nil c cN) : DupReach bN cN :=
  .of_sim (NormalFormAt.sim_of_coherent hb hbN ⟨.head h hcN.1, hcN.2⟩)

/-- A `SimP` step gives `DupReach` between the normal forms (they are related by `~`). -/
lemma sim_row {b c bN cN : LTerm} (hb : Coherent b) (h : SimP .nil b c)
    (hbN : NormalFormAt .nil b bN) (hcN : NormalFormAt .nil c cN) : DupReach bN cN :=
  .of_sim (nf_sim hb (.inr h) hbN hcN)

end RProjection

end SPEta
