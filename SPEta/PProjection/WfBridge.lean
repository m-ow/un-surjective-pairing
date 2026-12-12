import SPEta.PProjection.LabelHelpers
import SPEta.RProjection.NPath

/-!
# The bridge from `BridgeStep` chains to `DupReach`

`DupStepReach` holds (`PProjection.dupStepReach`). Here the bridge from `CatchesUp`-like chains to
`DupReach` (`ReflTransGen (DupNormAt .nil)`, then `Sim .nil`) on `NormalFormAt .nil` is built so
that it needs only `DupStepReach`:

* in a bridge chain only `DupStep` steps need `DupStepReach` (`NormStepAt` and `SimP` steps use
  only `Coherent`);
* a **short** `DupStep` (one undone by a `NormStepAt` step, e.g. by `Cancel` because its index is
  shorter than its label) does not need it: on normal forms it is `Sim .nil`;
* a `DupStep` from a `Wf` term uses `DupStepReach`;
* a `DupPair` step is admitted together with an expansion into such steps.

`BridgeStep` collects these steps and `BridgeCatchesUp` is `CatchesUp` with `BridgeStep` chains.
`RProjectionPlus.parSplit_normStep` (one `NormStepAt` step from the source of a `ParSplit`, with a
`BridgeCatchesUp` chain) and its iteration `RProjectionPlus.parSplit_normPath` use
`dupReach_of_bridgeCatchesUp` with `PProjection.dupStepReach`.

## Main results

`dupReach_of_bridgeSteps`, `dupReach_of_bridgeCatchesUp`.
-/

namespace SPEta

namespace PProjection

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

/-- Bridge steps at `.nil` without `DupPair`: a `NormStepAt` step, a `SimP` step, a short
`DupStep` (undone by a `NormStepAt` step), or a `DupStep` from a `Wf` term. -/
def BaseBridgeStep (a b : LTerm) : Prop :=
  NormStepAt .nil a b ∨ SimP .nil a b ∨ (CStep DupStep .nil a b ∧ NormStepAt .nil b a) ∨
    (CStep DupStep .nil a b ∧ Wf .nil a)

/-- A `BaseBridgeStep`, or a `DupPair` step `a → b` with an expansion: `b` reaches by
`NormStepAt .nil` a term that `a` reaches by `BaseBridgeStep` steps. -/
def BridgeStep (a b : LTerm) : Prop :=
  BaseBridgeStep a b ∨ (CStep RProjection.DupPair .nil a b ∧
    ∃ e, ReflTransGen (NormStepAt .nil) b e ∧ ReflTransGen BaseBridgeStep a e)

lemma baseBridgeStep_coherent {a b : LTerm} (h : BaseBridgeStep a b)
    (ca : Coherent a) : Coherent b := by
  rcases h with h | h | ⟨h, -⟩ | ⟨h, -⟩
  · exact coherent_of_normStep h ca
  · exact h.coherent.2
  · exact coherent_dupStep h ca
  · exact coherent_dupStep h ca

lemma reflTransGen_baseBridgeStep_coherent {a b : LTerm} (h : ReflTransGen BaseBridgeStep a b)
    (ca : Coherent a) : Coherent b := by
  induction h with
  | refl => exact ca
  | tail _ h ih => exact baseBridgeStep_coherent h ih

lemma bridgeStep_coherent {a b : LTerm} (h : BridgeStep a b) (ca : Coherent a) : Coherent b := by
  rcases h with h | ⟨h, -⟩
  · exact baseBridgeStep_coherent h ca
  · exact coherent_dupPair h ca

lemma reflTransGen_bridgeStep_coherent {a b : LTerm} (h : ReflTransGen BridgeStep a b)
    (ca : Coherent a) : Coherent b := by
  induction h with
  | refl => exact ca
  | tail _ h ih => exact bridgeStep_coherent h ih

/-- A `BaseBridgeStep`, read on `NormalFormAt .nil`, is `DupReach`: a `NormStepAt` step
(`normStep_row`), a `SimP` step (`sim_row`), a short `DupStep` (`Sim .nil`, by
`NormalFormAt.sim_of_coherent`), a `DupStep` from a `Wf` term (`hDupStep`). -/
theorem dupReach_of_baseBridgeStep (hDupStep : DupStepReach) {a b aN bN : LTerm}
    (h : BaseBridgeStep a b) (ca : Coherent a) (haN : NormalFormAt .nil a aN)
    (hbN : NormalFormAt .nil b bN) : DupReach aN bN := by
  rcases h with h | h | ⟨h, hn⟩ | ⟨h, hw⟩
  · exact normStep_row (ca) h haN hbN
  · exact sim_row (ca) h haN hbN
  · exact .of_sim (NormalFormAt.sim_of_coherent ((coherent_dupStep h ca))
      ⟨.head hn haN.1, haN.2⟩ hbN)
  · exact hDupStep ca hw h haN hbN

theorem dupReach_of_baseBridgeSteps (hDupStep : DupStepReach) {a b aN bN : LTerm}
    (h : ReflTransGen BaseBridgeStep a b) (ca : Coherent a) (haN : NormalFormAt .nil a aN)
    (hbN : NormalFormAt .nil b bN) : DupReach aN bN := by
  induction h generalizing bN with
  | refl => exact .of_sim (NormalFormAt.sim_of_coherent (ca) haN hbN)
  | @tail b c hab hbc ih =>
    obtain ⟨bN', hbN'⟩ := exists_normalFormAt .nil b
    have cb : Coherent b := reflTransGen_baseBridgeStep_coherent hab ca
    have gbN : Coherent bN' := coherent_of_reflTransGen hbN'.1 (cb)
    exact DupReach.trans gbN (ih hbN') (dupReach_of_baseBridgeStep hDupStep hbc cb hbN' hbN)

theorem dupReach_of_bridgeStep (hDupStep : DupStepReach) {a b aN bN : LTerm} (h : BridgeStep a b)
    (ca : Coherent a) (haN : NormalFormAt .nil a aN) (hbN : NormalFormAt .nil b bN) :
    DupReach aN bN := by
  rcases h with h | ⟨h, e, n, g⟩
  · exact dupReach_of_baseBridgeStep hDupStep h ca haN hbN
  · obtain ⟨eN, heN⟩ := exists_normalFormAt .nil e
    obtain ⟨c, p, s⟩ := dupReach_of_baseBridgeSteps hDupStep g ca haN heN
    have cb : Coherent _ := coherent_dupPair h ca
    have s' : Sim .nil bN eN := NormalFormAt.sim_of_coherent (cb) hbN ⟨n.trans heN.1, heN.2⟩
    exact ⟨c, p, (Sim.equivalence _).trans s ((Sim.equivalence _).symm s')⟩

/-- **The bridge for `BridgeStep` chains**, with only `DupStepReach`. -/
theorem dupReach_of_bridgeSteps (hDupStep : DupStepReach) {a b aN bN : LTerm}
    (h : ReflTransGen BridgeStep a b) (ca : Coherent a) (haN : NormalFormAt .nil a aN)
    (hbN : NormalFormAt .nil b bN) : DupReach aN bN := by
  induction h generalizing bN with
  | refl => exact .of_sim (NormalFormAt.sim_of_coherent (ca) haN hbN)
  | @tail b c hab hbc ih =>
    obtain ⟨bN', hbN'⟩ := exists_normalFormAt .nil b
    have cb : Coherent b := reflTransGen_bridgeStep_coherent hab ca
    have gbN : Coherent bN' := coherent_of_reflTransGen hbN'.1 (cb)
    exact DupReach.trans gbN (ih hbN') (dupReach_of_bridgeStep hDupStep hbc cb hbN' hbN)

/-- `CatchesUp` at `.nil` with `BridgeStep` chains. -/
def BridgeCatchesUp (d d' : LTerm) : Prop :=
  ∃ e, ReflTransGen (NormStepAt .nil) d e ∧ ReflTransGen BridgeStep d' e

/-- **The bridge**, with only `DupStepReach`: if `BridgeCatchesUp d d'`, then the normal form of
`d'` reaches the normal form of `d` by `DupReach`. -/
theorem dupReach_of_bridgeCatchesUp (hDupStep : DupStepReach) {d d' dN d'N : LTerm}
    (h : BridgeCatchesUp d d') (cd : Coherent d) (cd' : Coherent d')
    (hdN : NormalFormAt .nil d dN) (hd'N : NormalFormAt .nil d' d'N) : DupReach d'N dN := by
  obtain ⟨e, n, g⟩ := h
  obtain ⟨eN, heN⟩ := exists_normalFormAt .nil e
  obtain ⟨c, p, s⟩ := dupReach_of_bridgeSteps hDupStep g cd' hd'N heN
  have s' : Sim .nil dN eN := NormalFormAt.sim_of_coherent (cd) hdN ⟨n.trans heN.1, heN.2⟩
  exact ⟨c, p, (Sim.equivalence _).trans s ((Sim.equivalence _).symm s')⟩

end PProjection

end SPEta
