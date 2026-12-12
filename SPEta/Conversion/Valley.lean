import SPEta.Conversion.RawSteps
import SPEta.RProjectionPlus.ParInstance
import SPEta.PProjection.Result
import SPEta.Confluence.ParPlus.ChurchRosser

/-!
# The valley: convertible terms have starts with `Sim`-related `DupDev`-reducts

`dupDevSys` is the labelled system with step `ParPlus.DupDev`, equivalence `Sim .nil` and invariant
`Good` (`Coherent`, `NormalAt .nil` and `Wf .nil`), as a `ValleyLemma.LabSys`; `hypsJ_dupDevSys`
discharges its `HypsJ` with `ParPlus.dupDev_church_rosser` and `ParPlus.dupDevs_sim`.

In this file `∼` is `Sim .nil`, `=*` is `DupDevConv`, `↠N` is `ReflTransGen (NormStepAt .nil)`, and
`a^N` is a normal form of `a` (`NormalFormAt .nil a a^N`).

`dupDevConv_start` goes through raw chains: a conversion is an `EqvGen (RawAt .nil)` chain
(`Conversion.conv_raw`), and `dupDevConv_raw` handles one raw step between normal forms. A `RedRule`
step is a `LabSys.Par` development; `RProjectionPlus.par_normPath` commutes it with `a ↠N a^N`,
which leaves one `ParPlus.DevNorm` step at `a^N`, a `DupDev` step. A `DupStep` is handled by
`PProjection.dupStepReach`, which gives a `DupReach`: a `DupDev` step up to `∼`
(`ParPlus.dupDev_of_dupReach`). Each node of the conversion is `Wf`:

* normal forms of `Wf` terms (`RProjection.wf_reflTransGen_normStep`), and `∼`-images (`Sim.wf`);
* a raw `DupStep` may break `Wf`, but not at the normal form of its target
  (`RProjection.wf_dupStep_nf`); so the chain invariant `NormalWf` is "`Coherent`, and every normal
  form is `Wf`".

## Main results

* `dupDevConv_raw`: a raw step gives `=*` between normal forms;
* `dupDevConv_chain`: so does a chain of raw steps, starting or ending at a `NormalWf` term;
* `dupDevConv_start`: convertible terms have `=*`-related starts;
* `joinable_of_conv`: the valley, used by `un` through `ReadBack.un_of_startsJoinable`.
-/

namespace SPEta

set_option autoImplicit false

namespace Conversion

open LabTerm LTerm LabSys RProjection Relation Confluence ParPlus Conversion

/-- The labelled system with step `ParPlus.DupDev`, as a `ValleyLemma.LabSys`. -/
def dupDevSys : ValleyLemma.LabSys where
  T := LTerm
  step := DupDev
  sim := Sim .nil
  good := Good

/-- `HypsJ` for `dupDevSys`: Church–Rosser of `DupDev` modulo `∼`, and `∼` simulates
`ReflTransGen DupDev`. -/
theorem hypsJ_dupDevSys : dupDevSys.HypsJ where
  sim_equiv := Sim.equivalence _
  good_step := fun _ _ ha hs => good_dupDev ha hs
  conf := fun _ _ _ ha hab hac => dupDev_church_rosser ha hab hac
  coh := fun _ _ _ ha e h => dupDevs_sim ha e h

/-- The conversion of `dupDevSys` (`DupDev` and `∼` links), through `Good` terms. -/
abbrev DupDevConv : LTerm → LTerm → Prop := dupDevSys.SysConvG

/-- A `∼` link from a `Good` term. -/
lemma dupDevConv_sim {a b : LTerm} (ga : Good a) (s : Sim .nil a b) : DupDevConv a b :=
  EqvGen.rel _ _ ⟨ga, good_sim ga s, .inr s⟩

/-- A `DupDev` link from a `Good` term. -/
lemma dupDevConv_dupDev {a b : LTerm} (ga : Good a) (h : DupDev a b) : DupDevConv a b :=
  EqvGen.rel _ _ ⟨ga, good_dupDev ga h, .inl h⟩

/-- A `DupReach` from a `Good` term gives `=*`. -/
lemma dupDevConv_dupReach {a b : LTerm} (ga : Good a) (h : DupReach a b) : DupDevConv a b := by
  obtain ⟨c, hc, s, gc⟩ := dupDev_of_dupReach ga h
  exact EqvGen.trans _ _ _ (dupDevConv_dupDev ga hc) (dupDevConv_sim gc s)

/-- **A raw step gives `=*` (through `Good` terms) between normal forms.** A `RedRule` step:
`RProjectionPlus.par_normPath` along `a ↠N a^N` leaves one `ParPlus.DevNorm` step at `a^N`. A
`DupStep`: `PProjection.dupStepReach`. A `NormStepAt` or `SimP` step: the normal forms are related
by `∼` (`NormalFormAt.sim_of_coherent`, `LabSys.nf_sim`). -/
theorem dupDevConv_raw {a b : LTerm} (h : RawAt .nil a b) {na nb : LTerm}
    (hna : NormalFormAt .nil a na)
    (hnb : NormalFormAt .nil b nb) : DupDevConv na nb := by
  obtain ⟨ha, hw, hs | hs | hs | hs⟩ := h
  · obtain ⟨c, dc, hc, hpc, hr⟩ := RProjectionPlus.par_normPath a hw (LabSys.par_of_rStep hs ha)
    obtain ⟨dcN, hdcN⟩ := exists_normalFormAt .nil dc
    exact EqvGen.trans _ _ _
      (dupDevConv_sim (PChurchRosser.good_of_normalFormAt ha hw hna)
          (NormalFormAt.sim_of_coherent ha hna hc))
      (dupDevConv_dupDev (PChurchRosser.good_of_normalFormAt ha hw hc)
        ⟨c, dcN, .refl, ⟨dc, RProjectionPlus.of_par hpc, hdcN⟩, hr hnb hdcN⟩)
  · exact dupDevConv_dupReach (PChurchRosser.good_of_normalFormAt ha hw hna)
      (PProjection.dupStepReach ha hw hs hna hnb)
  · exact dupDevConv_sim (PChurchRosser.good_of_normalFormAt ha hw hna)
      (NormalFormAt.sim_of_coherent ha hna ⟨.head hs hnb.1, hnb.2⟩)
  · exact dupDevConv_sim (PChurchRosser.good_of_normalFormAt ha hw hna)
      (LabSys.nf_sim ha (.inr hs) hna hnb)

/-- The chain invariant: `Coherent`, and every normal form at `.nil` is `Wf`. -/
def NormalWf (a : LTerm) : Prop := Coherent a ∧ ∀ na, NormalFormAt .nil a na → Wf .nil na

/-- A `Coherent` term `Wf` at `.nil` is `NormalWf`. -/
lemma normalWf_of_wf {a : LTerm} (ga : Coherent a) (wa : Wf .nil a) : NormalWf a :=
  ⟨ga, fun _ h => RProjection.wf_reflTransGen_normStep h.1 wa⟩

/-- The normal forms of a `NormalWf` term are `Good`. -/
lemma good_of_normalWf {a na : LTerm} (g : NormalWf a) (h : NormalFormAt .nil a na) : Good na :=
  ⟨coherent_of_reflTransGen h.1 g.1, h.2, g.2 _ h⟩

/-- The target of a raw step is `NormalWf` (for a `DupStep`, by `RProjection.wf_dupStep_nf`). -/
lemma normalWf_of_rawAt {a b : LTerm} (h : RawAt .nil a b) : NormalWf b := by
  refine ⟨(rawAt_coherent h).2, fun nb hnb => ?_⟩
  obtain ⟨ha, hw, hs | hs | hs | hs⟩ := h
  · exact RProjection.wf_reflTransGen_normStep hnb.1 (RProjection.wf_rStep hs hw)
  · exact RProjection.wf_dupStep_nf ha hw hs hnb
  · exact RProjection.wf_reflTransGen_normStep hnb.1 (RProjection.wf_normStep hs hw)
  · exact RProjection.wf_reflTransGen_normStep hnb.1 (hs.wf hw)

/-- A chain of raw steps with one `NormalWf` end has both ends `NormalWf`, and gives `=*` between
any normal forms of its ends. -/
theorem dupDevConv_chain {a b : LTerm} (h : EqvGen (RawAt .nil) a b) :
    (NormalWf a ∨ NormalWf b) → NormalWf a ∧ NormalWf b ∧
    ∀ {na nb : LTerm}, NormalFormAt .nil a na → NormalFormAt .nil b nb → DupDevConv na nb := by
  induction h with
  | rel a b r =>
    intro _
    exact ⟨normalWf_of_wf r.1 r.2.1, normalWf_of_rawAt r, fun hna hnb => dupDevConv_raw r hna hnb⟩
  | refl a =>
    intro g
    have ga : NormalWf a := g.elim id id
    exact ⟨ga, ga, fun hna hnb =>
      dupDevConv_sim (good_of_normalWf ga hna) (NormalFormAt.sim_of_coherent ga.1 hna hnb)⟩
  | symm a b _ ih =>
    intro g
    obtain ⟨ga, gb, f⟩ := ih g.symm
    exact ⟨gb, ga, fun hna hnb => EqvGen.symm _ _ (f hnb hna)⟩
  | trans a b c _ _ ih1 ih2 =>
    intro g
    have key : NormalWf b := by
      rcases g with g | g
      · exact (ih1 (.inl g)).2.1
      · exact (ih2 (.inr g)).1
    obtain ⟨ga, -, f1⟩ := ih1 (.inr key)
    obtain ⟨-, gc, f2⟩ := ih2 (.inl key)
    obtain ⟨nb, hnb⟩ := exists_normalFormAt .nil b
    exact ⟨ga, gc, fun hna hnc => EqvGen.trans _ _ _ (f1 hna hnb) (f2 hnb hnc)⟩

/-- **Convertible terms have `=*`-related starts**, through `Good` terms. -/
theorem dupDevConv_start {M N : PreTerm} (hM : PreTerm.lc M) (hc : Conv M N) :
    DupDevConv (start M) (start N) :=
  (dupDevConv_chain (conv_raw hc)
    (.inl (normalWf_of_wf (LabSys.coherent_embed hM) (RProjection.wf_embed M _)))).2.2
    (normalFormAt_start M) (normalFormAt_start N)

/-- **The valley**: the starts of convertible terms have `DupDev`-reducts related by `∼`. From
`dupDevConv_start` and `hypsJ_dupDevSys` by `ValleyLemma.LabSys.joinable_of_sysConvG`;
`ReadBack.un_of_startsJoinable` turns it into `UN`. -/
theorem joinable_of_conv {M N : PreTerm} (hM : PreTerm.lc M) (hc : Conv M N) :
    dupDevSys.Joinable (start M) (start N) :=
  ValleyLemma.LabSys.joinable_of_sysConvG hypsJ_dupDevSys (dupDevConv_start hM hc)

end Conversion

end SPEta
