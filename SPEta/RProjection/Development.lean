import SPEta.RProjection.Substitution

/-!
# `CatchesUp`, and lifting steps to a higher label

`CatchesUp β d d'`: `d'` reaches by `MoveAll β` (a `NormStepAt` step, a `DupStep`, a `SimP` step or
a `DupPair` step, in any order) a `NormStepAt`-reduct of `d`. The `SimP` steps are harmless on
normal forms, which respect `~` (`LabSys.nf_sim`).

In this file `~` is `Sim`, `N*` is `ReflTransGen (NormStepAt ℓ)`, and `ℓ ≤ ℓ'` is `LabLe ℓ ℓ'`.

## Main results

* `dupStep_lift`: a `DupStep` in context seen at a higher label is a `DupStep`, or `~` when its
  position has become transient (the `DupStep` analogue of `normStep_lift`);
* `reflTransGen_normStep_mono`: `N*` at `ℓ` is `N*` at `ℓ' ≥ ℓ` up to a final `~`;
* `CatchesUp.conv`: the two sides of `CatchesUp` have convertible erasures;
* the generic `MoveSim`/`MoveAll` chain lemmas used by the `Wf`-tracked chains of `RProjectionPlus`.

The commutation itself is proved once, with `Wf`-tracked chains, for `RProjectionPlus.SplitDev`
(`RProjectionPlus.normComm`, uniform in `sp`; `LabSys.Par` is `sp := false`).
-/

namespace SPEta

set_option autoImplicit false

namespace RProjection

open LabTerm LTerm LabSys LabRename RProjection
  Relation
open RProjection (DupPair DupAny cStep_map cStep_dupAny_split dupAny_subLift coherent_dupAny
    erase_dupAny dupPair_rn)

/-! ## The relation -/

/-- A `NormStepAt` step, a `DupStep` or a `SimP` step, at root label `β`. -/
def MoveSim (β : Lab) (a b : LTerm) : Prop := Move β a b ∨ SimP β a b

/-- `MoveSim`, or a `DupPair` step. -/
def MoveAll (β : Lab) (a b : LTerm) : Prop := MoveSim β a b ∨ CStep DupPair β a b

/-- `d'` reaches by `MoveAll` a `NormStepAt`-reduct of `d`. -/
def CatchesUp (β : Lab) (d d' : LTerm) : Prop :=
  ∃ e, ReflTransGen (NormStepAt β) d e ∧ ReflTransGen (MoveAll β) d' e

lemma moveSim_coherent {β : Lab} {a b : LTerm} (h : MoveSim β a b)
    (ha : Coherent a) : Coherent b := by
  rcases h with (h | h) | h
  · exact coherent_of_normStep h ha
  · exact coherent_dupStep h ha
  · exact h.coherent.2

/-! ## Lifting a `DupStep` -/

lemma dupStep_mono {ℓ ℓ' : Lab} {t t' : LTerm} (h : DupStep ℓ t t') (hle : LabLe ℓ ℓ')
    (hT : ℓ' ≠ .T) : DupStep ℓ' t t' := by
  cases h with
  | mk hp hn => exact .mk ((hle.resolve_left hT).2 _ hp) hn

/-- A `DupStep` in context seen at a higher label is at most one `DupStep`, followed by `~` (which
is a `SimP` step when its position has become transient). -/
theorem dupStep_lift {ℓ ℓ' : Lab} {t t' : LTerm} (h : CStep DupStep ℓ t t') (hc : Coherent t)
    (hle : LabLe ℓ ℓ') : ∃ u, ReflGen (CStep DupStep ℓ') t u ∧ Sim ℓ' u t' := by
  rcases CStep.lift_or_sim (r := DupStep) (fun r hle hT => dupStep_mono r hle hT)
    (fun z y _ _ _ h => dupStep_rn z y h) coherent_dupStep
    (fun h _ => by rw [erase_dupStep h]; exact .refl _) h hc hle with st | sm
  exacts [⟨t', .single st, .inl rfl⟩, ⟨t, .refl, sm⟩]

/-! ## Lifting `NormStepAt` paths, and coherence along `MoveAll` -/

/-- `N*` at `ℓ` is `N*` at `ℓ' ≥ ℓ` up to a final `~`. -/
lemma reflTransGen_normStep_mono {ℓ ℓ' : Lab} {d e : LTerm} (h : ReflTransGen (NormStepAt ℓ) d e)
    (hd : Coherent d)
    (hle : LabLe ℓ ℓ') : ∃ e₁, ReflTransGen (NormStepAt ℓ') d e₁ ∧ Sim ℓ' e₁ e := by
  induction h with
  | refl => exact ⟨d, .refl, .inl rfl⟩
  | @tail b c hb hbc ih =>
    obtain ⟨e₁, h₁, hs⟩ := ih
    rcases normStep_lift_or_sim hbc (coherent_of_reflTransGen hb hd) hle with st | sm
    · obtain ⟨g, hg, sg⟩ := simNormComm ℓ' b e₁ c ((Sim.equivalence ℓ').symm hs) st
      exact ⟨g, h₁.tail hg, (Sim.equivalence ℓ').symm sg⟩
    · exact ⟨e₁, h₁, (Sim.equivalence ℓ').trans hs sm⟩

lemma coherent_dupPair {β : Lab} {a b : LTerm} (h : CStep DupPair β a b)
    (ha : Coherent a) : Coherent b :=
  coherent_dupAny (cStep_map (fun _ _ _ h => .inr h) h) ha

lemma moveAll_coherent {β : Lab} {a b : LTerm} (h : MoveAll β a b)
    (ha : Coherent a) : Coherent b := by
  rcases h with h | h
  · exact moveSim_coherent h ha
  · exact coherent_dupPair h ha

lemma reflTransGen_moveAll_coherent {β : Lab} {a b : LTerm} (h : ReflTransGen (MoveAll β) a b)
    (ha : Coherent a) :
    Coherent b := by
  induction h with
  | refl => exact ha
  | tail _ h ih => exact moveAll_coherent h ih

lemma lsubst_id (z : ℕ) : ∀ t : LTerm, lsubst z (.fvar z) t = t
  | .bvar _ => rfl
  | .fvar w => by by_cases h : w = z <;> simp [lsubst, h]
  | .abs t => by simp only [lsubst]; rw [lsubst_id z t]
  | .app t u => by simp only [lsubst]; rw [lsubst_id z t, lsubst_id z u]
  | .D | .F | .S => rfl
  | .pair _ a b => by simp only [lsubst]; rw [lsubst_id z a, lsubst_id z b]

/-! ## Labels -/

/-- `N*` in head position never lowers the argument's label. -/
lemma argLab_le_reflTransGen_normStep {β : Lab} {t t' : LTerm}
    (h : ReflTransGen (NormStepAt β) t t') :
    LabLe (argLab t β) (argLab t' β) := by
  induction h with
  | refl => exact LabLe.refl _
  | tail _ h ih => exact LabLe.trans ih (argLab_le_cStep headSafe_normRule h)

/-! ## `erase` along `MoveSim` -/

lemma moveSim_conv {β : Lab} {a b : LTerm} (h : MoveSim β a b) (ha : Coherent a) :
    Conv (erase a) (erase b) := by
  rcases h with (h | h) | h
  · exact conv_erase_of_normStep h (ha)
  · rw [erase_dupStep h]; exact .refl _
  · exact h.conv

lemma moveAll_conv {β : Lab} {a b : LTerm} (h : MoveAll β a b) (ha : Coherent a) :
    Conv (erase a) (erase b) := by
  rcases h with h | h
  · exact moveSim_conv h ha
  · rw [erase_cStep (fun _ _ _ h => erase_dupAny (.inr h)) h]; exact .refl _

lemma reflTransGen_moveAll_conv {β : Lab} {a b : LTerm} (h : ReflTransGen (MoveAll β) a b)
    (ha : Coherent a) :
    Conv (erase a) (erase b) := by
  induction h with
  | refl => exact .refl _
  | tail hab hbc ih => exact ih.trans (moveAll_conv hbc (reflTransGen_moveAll_coherent hab ha))

/-- The two sides of `CatchesUp` have convertible erasures. -/
theorem CatchesUp.conv {β : Lab} {d d' : LTerm} (h : CatchesUp β d d') (hd : Coherent d)
    (hd' : Coherent d') :
    Conv (erase d) (erase d') := by
  obtain ⟨e, h1, h2⟩ := h
  exact (conv_reflTransGen_normStep hd h1).trans (reflTransGen_moveAll_conv h2 hd').symm

/-! ## A defined label is the `cons` of its head and tail -/

lemma le_cons_tail {β : Lab} {b : Bool} (hβ : β ≠ .T) (hb : β.head = some b) :
    LabLe β ((β.tail).cons b) := by
  rw [Lab.cons_tail hβ hb]; exact LabLe.refl _

/-! ## No `NormStepAt` step from a constant -/

lemma no_step_D {β : Lab} {t : LTerm} (h : NormStepAt β .D t) : False := by
  cases h with
  | root _ r => rcases r with (h | h | h) | h <;> cases h

lemma no_step_F {β : Lab} {t : LTerm} (h : NormStepAt β .F t) : False := by
  cases h with
  | root _ r => rcases r with (h | h | h) | h <;> cases h

lemma no_step_S {β : Lab} {t : LTerm} (h : NormStepAt β .S t) : False := by
  cases h with
  | root _ r => rcases r with (h | h | h) | h <;> cases h

end RProjection

end SPEta
