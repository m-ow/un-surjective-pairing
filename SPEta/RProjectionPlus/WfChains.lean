import SPEta.PProjection.WfBridge

/-!
# `Wf`-tracked `CatchesUp` chains

`ChainTerm β ℓh b := Wf β b ∧ ℓh ≤ argLab b β`: a chain term at label `β` with head bound `ℓh`.
`ChainCatchesUp β ℓh d d'` is `CatchesUp β d d'` whose chain consists of `ChainTerm β ℓh` terms;
`ChainCatchesUp → CatchesUp`, and `ChainCatchesUp .nil _ → BridgeCatchesUp`. A `DupPair` step
`X ↦ [X,X]_α` from a `Wf` chain term is expanded into `BaseBridgeStep` steps (`dupPair_expand`).

In this file `~` is `Sim`, `<>` is the label `.nil`, `[a,b]_α` is `.pair α a b`, and `ℓ ≤ ℓ'` is
`LabLe ℓ ℓ'`.

## Main results

* the closure lemmas of `Chain` and `ChainCatchesUp` under contexts;
* `Chain.mono`, `ChainCatchesUp.mono`: label monotonicity;
* `chainCatchesUp_subst`: `ChainCatchesUp` is substitutive;
* `dupPair_expand`: a `DupPair` step from a `Wf` term is undone by `NormStepAt` on the target, after
  `NormStepAt` and at most one `DupStep` on the source;
* `chainCatchesUp_bridgeCatchesUp`: `ChainCatchesUp` at `<>` is `PProjection.BridgeCatchesUp`.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace RProjectionPlus

open LabTerm LTerm LabSys LabRename RProjection Relation
open RProjection (DupPair DupAny cStep_map cStep_dupAny_split dupAny_subLift coherent_dupAny)

/-! ## The invariant -/

/-- A chain term: `Wf` at the chain label, argument label at least the head bound `ℓh`. -/
def ChainTerm (β ℓh : Lab) (b : LTerm) : Prop := Wf β b ∧ LabLe ℓh (argLab b β)

/-- A `MoveAll` step into a `ChainTerm` term. -/
def ChainStep (β ℓh : Lab) (a b : LTerm) : Prop := MoveAll β a b ∧ ChainTerm β ℓh b

/-- A `MoveAll` chain all of whose terms are `ChainTerm`. -/
def Chain (β ℓh : Lab) (a b : LTerm) : Prop := ChainTerm β ℓh a ∧ ReflTransGen (ChainStep β ℓh) a b

/-- `CatchesUp` with a `ChainTerm` chain. -/
def ChainCatchesUp (β ℓh : Lab) (d d' : LTerm) : Prop :=
  ∃ e, ReflTransGen (NormStepAt β) d e ∧ Chain β ℓh d' e

lemma chainTerm_nil {β : Lab} {b : LTerm} (h : Wf β b) : ChainTerm β .nil b := ⟨h, LabLe.nil_le _⟩

lemma ChainTerm.mono {β β' ℓh : Lab} {b : LTerm} (h : ChainTerm β ℓh b)
    (hle : LabLe β β') : ChainTerm β' ℓh b :=
  ⟨wf_mono h.1 hle, LabLe.trans h.2 (hle.argLab b)⟩

lemma ChainTerm.weaken {β ℓ₀ ℓh : Lab} {b : LTerm} (h : ChainTerm β ℓh b)
    (hle : LabLe ℓ₀ ℓh) : ChainTerm β ℓ₀ b :=
  ⟨h.1, LabLe.trans hle h.2⟩

lemma ChainTerm.sim {β ℓh : Lab} {u b : LTerm} (hs : Sim β u b)
    (h : ChainTerm β ℓh b) : ChainTerm β ℓh u := by
  rcases hs with rfl | hs
  · exact h
  refine ⟨hs.symm.wf h.1, ?_⟩
  by_cases hT : β = .T
  · subst hT; rw [argLab_T]; exact .top _
  · rw [hs.argLab_eq hT _]; exact h.2

lemma Chain.refl {β ℓh : Lab} {a : LTerm} (h : ChainTerm β ℓh a) : Chain β ℓh a a := ⟨h, .refl⟩

lemma Chain.trans {β ℓh : Lab} {a b c : LTerm} (h1 : Chain β ℓh a b) (h2 : Chain β ℓh b c) :
    Chain β ℓh a c := ⟨h1.1, h1.2.trans h2.2⟩

lemma Chain.tail {β ℓh : Lab} {a b c : LTerm} (h : Chain β ℓh a b) (s : MoveAll β b c)
    (hc : ChainTerm β ℓh c) : Chain β ℓh a c := ⟨h.1, h.2.tail ⟨s, hc⟩⟩

lemma Chain.head {β ℓh : Lab} {a b c : LTerm} (ha : ChainTerm β ℓh a) (s : MoveAll β a b)
    (h : Chain β ℓh b c) : Chain β ℓh a c := ⟨ha, .head ⟨s, h.1⟩ h.2⟩

lemma Chain.single {β ℓh : Lab} {a b : LTerm} (ha : ChainTerm β ℓh a) (s : MoveAll β a b)
    (hb : ChainTerm β ℓh b) : Chain β ℓh a b := (Chain.refl ha).tail s hb

lemma Chain.last {β ℓh : Lab} {a b : LTerm} (h : Chain β ℓh a b) : ChainTerm β ℓh b := by
  obtain ⟨ha, h⟩ := h
  induction h with
  | refl => exact ha
  | tail _ s _ => exact s.2

lemma Chain.moveAll {β ℓh : Lab} {a b : LTerm} (h : Chain β ℓh a b) :
    ReflTransGen (MoveAll β) a b :=
  reflTransGen_mono (fun _ _ s => s.1) h.2

lemma Chain.weaken {β ℓ₀ ℓh : Lab} {a b : LTerm} (h : Chain β ℓh a b) (hle : LabLe ℓ₀ ℓh) :
    Chain β ℓ₀ a b := by
  obtain ⟨ha, h⟩ := h
  exact ⟨ha.weaken hle, reflTransGen_mono (fun _ _ s => ⟨s.1, s.2.weaken hle⟩) h⟩

lemma Chain.coherent {β ℓh : Lab} {a b : LTerm} (h : Chain β ℓh a b)
    (ca : Coherent a) : Coherent b :=
  reflTransGen_moveAll_coherent h.moveAll ca

/-- A one-step `ReflGen` followed by `~` into a `ChainTerm` term. -/
lemma Chain.of_reflGen_sim {β ℓh : Lab} {a u b : LTerm} (ha : ChainTerm β ℓh a)
    (r : ReflGen (MoveAll β) a u) (s : Sim β u b) (hb : ChainTerm β ℓh b) : Chain β ℓh a b := by
  have hu : ChainTerm β ℓh u := hb.sim s
  have c1 : Chain β ℓh a u := by
    cases r with
    | refl => exact .refl ha
    | single r => exact .single ha r hu
  rcases s with rfl | s
  · exact c1
  · exact c1.tail (.inl (.inr s)) hb

lemma ChainCatchesUp.toCatchesUp {β ℓh : Lab} {d d' : LTerm}
    (h : ChainCatchesUp β ℓh d d') : CatchesUp β d d' := by
  obtain ⟨e, n, g⟩ := h
  exact ⟨e, n, g.moveAll⟩

lemma ChainCatchesUp.weaken {β ℓ₀ ℓh : Lab} {d d' : LTerm} (h : ChainCatchesUp β ℓh d d')
    (hle : LabLe ℓ₀ ℓh) :
    ChainCatchesUp β ℓ₀ d d' := by
  obtain ⟨e, n, g⟩ := h
  exact ⟨e, n, g.weaken hle⟩

lemma ChainCatchesUp.refl {β ℓh : Lab} {d : LTerm}
    (h : ChainTerm β ℓh d) : ChainCatchesUp β ℓh d d :=
  ⟨d, .refl, .refl h⟩

lemma ChainCatchesUp.of_reflTransGen_normStep {β ℓh : Lab} {d d' : LTerm}
    (h : ReflTransGen (NormStepAt β) d d')
    (hd' : ChainTerm β ℓh d') : ChainCatchesUp β ℓh d d' := ⟨d', h, .refl hd'⟩

/-- If `M` is not a fixed head and `β ≠ .T`, then `argLab M β = .nil`, so head bound `.nil` is head
bound `argLab M β`. -/
lemma ChainCatchesUp.of_notFixed {β : Lab} (hβ : β ≠ .T) {M d d' : LTerm} (hM : ¬ FixedHead M)
    (h : ChainCatchesUp β .nil d d') : ChainCatchesUp β (argLab M β) d d' := by
  rw [argLab_of_not_fixed hM]; simp only [hβ, ite_false]; exact h

/-! ## Mapping chains through contexts -/

/-- Transport a `ChainTerm` chain through `f`, tracking coherence of the source terms. -/
lemma Chain.map {β β' ℓh ℓh' : Lab} (f : LTerm → LTerm)
    (hf : ∀ a b, Coherent a → ChainTerm β ℓh a → MoveAll β a b → MoveAll β' (f a) (f b))
    (hg : ∀ b, Coherent b → ChainTerm β ℓh b → ChainTerm β' ℓh' (f b)) {a b : LTerm}
    (h : Chain β ℓh a b) (ca : Coherent a) : Chain β' ℓh' (f a) (f b) := by
  obtain ⟨ha, h⟩ := h
  refine ⟨hg _ ca ha, ?_⟩
  have : (Coherent b ∧ ChainTerm β ℓh b) ∧ ReflTransGen (ChainStep β' ℓh') (f a) (f b) := by
    induction h with
    | refl => exact ⟨⟨ca, ha⟩, .refl⟩
    | tail _ s ih =>
      obtain ⟨⟨cb, hb⟩, r⟩ := ih
      exact ⟨⟨moveAll_coherent s.1 cb, s.2⟩, r.tail
          ⟨hf _ _ cb hb s.1, hg _ (moveAll_coherent s.1 cb) s.2⟩⟩
  exact this.2

/-- Transport a `ChainTerm` chain through `f`, tracking coherence of the image terms. -/
lemma Chain.map_of_coherent_image {β β' ℓh ℓh' : Lab} (f : LTerm → LTerm)
    (hf : ∀ a b, Coherent (f a) → ChainTerm β ℓh a → MoveAll β a b → MoveAll β' (f a) (f b))
    (hg : ∀ b, ChainTerm β ℓh b → ChainTerm β' ℓh' (f b)) {a b : LTerm} (h : Chain β ℓh a b)
    (ca : Coherent (f a)) : Chain β' ℓh' (f a) (f b) := by
  obtain ⟨ha, h⟩ := h
  refine ⟨hg _ ha, ?_⟩
  have : (Coherent (f b) ∧ ChainTerm β ℓh b) ∧ ReflTransGen (ChainStep β' ℓh') (f a) (f b) := by
    induction h with
    | refl => exact ⟨⟨ca, ha⟩, .refl⟩
    | tail _ s ih =>
      obtain ⟨⟨cb, hb⟩, r⟩ := ih
      have s' := hf _ _ cb hb s.1
      exact ⟨⟨moveAll_coherent s' cb, s.2⟩, r.tail ⟨s', hg _ s.2⟩⟩
  exact this.2

/-- Head position: the argument `u` is `Wf` at the head bound. -/
lemma Chain.appL {β ℓh : Lab} (hβ : β ≠ .T) {a b u : LTerm} (h : Chain β ℓh a b) (ca : Coherent a)
    (cu : Coherent u) (hu : Wf ℓh u) : Chain β .nil (.app a u) (.app b u) := by
  refine h.map (fun w => .app w u) (fun a b _ _ h => ?_) (fun b _ hb => ?_) ca
  · rcases h with ((h | h) | h) | h
    · exact .inl (.inl (.inl (.appL h)))
    · exact .inl (.inl (.inr (.appL h)))
    · exact .inl (.inr (.app hβ h (SimP.refl cu _)))
    · exact .inr (.appL h)
  · exact chainTerm_nil ⟨trivial, hb.1, wf_mono hu hb.2⟩

/-- Argument position: a chain for `a` at `argLab t β` is a chain for `t a` at `β`, with head
bound `argLab (t a) β` (which does not depend on `a`). -/
lemma Chain.appR {β ℓh : Lab} (hβ : β ≠ .T) {t a b : LTerm} (ct : Coherent t) (wt : Wf β t)
    (h : Chain (argLab t β) ℓh a b) (ca : Coherent a) :
    Chain β (argLab (.app t a) β) (.app t a) (.app t b) := by
  refine h.map (fun w => .app t w) (fun a b _ _ h => ?_) (fun b _ hb => ?_) ca
  · rcases h with ((h | h) | h) | h
    · exact .inl (.inl (.inl (.appR h)))
    · exact .inl (.inl (.inr (.appR h)))
    · exact .inl (.inr (.app hβ (SimP.refl ct _) h))
    · exact .inr (.appR h)
  · exact ⟨⟨trivial, wt, hb.1⟩, by rw [argLab_app_eq t a b]; exact LabLe.refl _⟩

lemma Chain.pairL {β ℓh : Lab} (hβ : β ≠ .T) {α : List Bool} {a b c : LTerm}
    (h : Chain (compLab α false β) ℓh a b) (hc : Coherent (.pair α a c)) (hp : Pre α β)
    (wc : Wf (compLab α true β) c) : Chain β .nil (.pair α a c) (.pair α b c) := by
  refine h.map_of_coherent_image (fun w => .pair α w c) (fun a b ca _ h => ?_) (fun b hb => ?_) hc
  · obtain ⟨cv, _, cc⟩ := ca.pair_inv
    rcases h with ((h | h) | h) | h
    · exact .inl (.inl (.inl (.pairL h)))
    · exact .inl (.inl (.inr (.pairL h)))
    · exact .inl (.inr (simP_pair hβ ca (.pair (h.conv.symm.trans cv) h.coherent.2 cc) h
        (SimP.refl cc _)))
    · exact .inr (.pairL h)
  · exact chainTerm_nil ⟨.inr hp, hb.1, wc⟩

lemma Chain.pairR {β ℓh : Lab} (hβ : β ≠ .T) {α : List Bool} {a b c : LTerm}
    (h : Chain (compLab α true β) ℓh b c) (hc : Coherent (.pair α a b)) (hp : Pre α β)
    (wa : Wf (compLab α false β) a) : Chain β .nil (.pair α a b) (.pair α a c) := by
  refine h.map_of_coherent_image (fun w => .pair α a w) (fun b c ca _ h => ?_) (fun b hb => ?_) hc
  · obtain ⟨cv, ca', _⟩ := ca.pair_inv
    rcases h with ((h | h) | h) | h
    · exact .inl (.inl (.inl (.pairR h)))
    · exact .inl (.inl (.inr (.pairR h)))
    · exact .inl (.inr (simP_pair hβ ca (.pair (cv.trans h.conv) ca' h.coherent.2)
        (SimP.refl ca' _) h))
    · exact .inr (.pairR h)
  · exact chainTerm_nil ⟨.inr hp, wa, hb.1⟩

lemma wf_abs_close {β : Lab} {z : ℕ} {b : LTerm} (hb : b.lc) (h : Wf β b) :
    Wf β (.abs (LabRename.closeRec 0 z b)) := by
  refine ⟨trivial, (wf_openRec 0 z _ β).1 ?_⟩
  have e := openTerm_close (z := z) hb
  unfold LTerm.openTerm at e
  rw [e]; exact h

lemma wabs_close {β ℓh : Lab} (hβ : β ≠ .T) {s w : LTerm} {z : ℕ} (hz : z ∉ LTerm.fv s)
    (h : Chain β ℓh (openTerm s (.fvar z)) w) (hs : Coherent (openTerm s (.fvar z))) :
    Chain β .nil (.abs s) (.abs (LabRename.closeRec 0 z w)) := by
  have key := h.map (β' := β) (ℓh' := .nil) (fun x => .abs (LabRename.closeRec 0 z x))
    (fun a b ca _ h => ?_) (fun b cb hb => chainTerm_nil (wf_abs_close cb.lc hb.1)) hs
  · rwa [closeRec_openTerm_fvar hz] at key
  · rcases h with ((h | h) | h) | h
    · exact .inl (.inl (.inl (normStep_abs_close (fv_closeRec z a 0) (normStep_lc h ca.lc)
        (by rw [openTerm_close ca.lc]; exact h))))
    · exact .inl (.inl (.inr (cStep_abs_close (fun z y _ _ _ h => dupStep_rn z y h)
        (fv_closeRec z a 0) (coherent_dupStep h ca).lc (by rw [openTerm_close ca.lc]; exact h))))
    · exact .inl (.inr (simP_abs_close hβ ca h.lc.2 (.inr h)))
    · exact .inr (cStep_abs_close RProjection.dupPair_rn (fv_closeRec z a 0)
        (coherent_dupPair h ca).lc
        (by rw [openTerm_close ca.lc]; exact h))

/-! ## Lifting (label monotonicity of `ChainCatchesUp`) -/

/-- One `MoveAll` step at `ℓ` seen at `ℓ' ≥ ℓ`: at most one step, then `~`. -/
lemma moveAll_lift {ℓ ℓ' : Lab} {a b : LTerm} (h : MoveAll ℓ a b) (ha : Coherent a)
    (hle : LabLe ℓ ℓ') : ∃ u, ReflGen (MoveAll ℓ') a u ∧ Sim ℓ' u b := by
  rcases h with ((h | h) | h) | h
  · obtain ⟨u, hu, hs⟩ := normStep_lift h (ha) hle
    refine ⟨u, ?_, hs⟩
    cases hu with
    | refl => exact .refl
    | single h => exact .single (.inl (.inl (.inl h)))
  · obtain ⟨u, hu, hs⟩ := dupStep_lift h (ha) hle
    refine ⟨u, ?_, hs⟩
    cases hu with
    | refl => exact .refl
    | single h => exact .single (.inl (.inl (.inr h)))
  · exact ⟨b, .single (.inl (.inr (h.mono hle))), .inl rfl⟩
  · obtain ⟨E, hE, hs⟩ := dupAny_subLift (z := 0) (u := .fvar 0) (.fvar 0) trivial
      (cStep_map (fun _ _ _ h => .inr h) h) ha hle
    rw [lsubst_id] at hE hs
    refine ⟨E, ?_, hs⟩
    cases hE with
    | refl => exact .refl
    | single h =>
      rcases cStep_dupAny_split h ha with h | h
      · exact .single (.inl (.inl (.inr h)))
      · exact .single (.inr h)

theorem Chain.mono {ℓ ℓ' ℓh : Lab} {a b : LTerm} (h : Chain ℓ ℓh a b) (ca : Coherent a)
    (hle : LabLe ℓ ℓ') : Chain ℓ' ℓh a b := by
  obtain ⟨ha, h⟩ := h
  have : Coherent b ∧ Chain ℓ' ℓh a b := by
    induction h with
    | refl => exact ⟨ca, .refl (ha.mono hle)⟩
    | @tail b c _ s ih =>
      obtain ⟨cb, hc⟩ := ih
      obtain ⟨u, r, sm⟩ := moveAll_lift s.1 cb hle
      exact ⟨moveAll_coherent s.1 cb, hc.trans (.of_reflGen_sim hc.last r sm (s.2.mono hle))⟩
  exact this.2

theorem ChainCatchesUp.mono {ℓ ℓ' ℓh : Lab} {d d' : LTerm} (h : ChainCatchesUp ℓ ℓh d d')
    (hd : Coherent d)
    (hd' : Coherent d') (hle : LabLe ℓ ℓ') : ChainCatchesUp ℓ' ℓh d d' := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e₁, k1, ks⟩ := reflTransGen_normStep_mono h1 hd hle
  have g := h2.mono hd' hle
  refine ⟨e₁, k1, ?_⟩
  have ks' : Sim ℓ' e e₁ := (Sim.equivalence ℓ').symm ks
  rcases ks' with rfl | ks'
  · exact g
  · exact g.tail (.inl (.inr ks')) (g.last.sim ks)

/-! ## Substitution -/

section Subst

variable {z : ℕ} {u : LTerm}

lemma ChainTerm.lsubst (hW : Wf .nil u) {β ℓh : Lab} {a : LTerm} (h : ChainTerm β ℓh a) :
    ChainTerm β ℓh (lsubst z u a) :=
  ⟨RProjection.wf_lsubst z hW a h.1, LabLe.trans h.2 (argLab_le_lsubst z u β a)⟩

/-- One `MoveAll` step under `lsubst z u`: at most one step, then `~`. -/
lemma moveAll_lsubst_sim (cu : Coherent u) (hW : Wf .nil u) {β : Lab} {a b : LTerm}
    (h : MoveAll β a b)
    (ca : Coherent a) : ∃ E, ReflGen (MoveAll β) (lsubst z u a) E ∧ Sim β E (lsubst z u b) := by
  have ca' := coherent_lsubst z cu ca
  have pa : ∀ {E}, ReflGen (CStep RProjection.DupAny β) (lsubst z u a) E → Sim β E (lsubst z u b) →
      ∃ E, ReflGen (MoveAll β) (lsubst z u a) E ∧ Sim β E (lsubst z u b) := by
    intro E r s
    refine ⟨E, ?_, s⟩
    cases r with
    | refl => exact .refl
    | single st =>
      rcases RProjection.cStep_dupAny_split st ca' with q | q
      · exact .single (.inl (.inl (.inr q)))
      · exact .single (.inr q)
  rcases h with ((h | h) | h) | h
  · obtain ⟨E, r, s⟩ := RProjection.normStep_subLift (z := z) cu h ca (LabLe.refl β)
    refine ⟨E, ?_, s⟩
    cases r with
    | refl => exact .refl
    | single st => exact .single (.inl (.inl (.inl st)))
  · obtain ⟨E, r, s⟩ := RProjection.dupAny_subLift (z := z) cu hW
      (RProjection.cStep_map (fun _ _ _ q => .inl q) h) ca (LabLe.refl β)
    exact pa r s
  · exact ⟨_, .single (.inl (.inr (simP_lsubst z (SimP.refl cu .nil) h))), .inl rfl⟩
  · obtain ⟨E, r, s⟩ := RProjection.dupAny_subLift (z := z) cu hW
      (RProjection.cStep_map (fun _ _ _ q => .inr q) h) ca (LabLe.refl β)
    exact pa r s

theorem Chain.subst (cu : Coherent u) (hW : Wf .nil u) {β ℓh : Lab} {a b : LTerm}
    (h : Chain β ℓh a b) (ca : Coherent a) : Chain β ℓh (lsubst z u a) (lsubst z u b) := by
  obtain ⟨ha, h⟩ := h
  have : Coherent b ∧ Chain β ℓh (lsubst z u a) (lsubst z u b) := by
    induction h with
    | refl => exact ⟨ca, .refl (ha.lsubst hW)⟩
    | @tail b c _ s ih =>
      obtain ⟨cb, hc⟩ := ih
      obtain ⟨E, r, sm⟩ := moveAll_lsubst_sim (z := z) cu hW s.1 cb
      exact ⟨moveAll_coherent s.1 cb, hc.trans (.of_reflGen_sim hc.last r sm (s.2.lsubst hW))⟩
  exact this.2

/-- `ChainCatchesUp` is substitutive. -/
theorem chainCatchesUp_subst (cu : Coherent u) (hW : Wf .nil u) {β ℓh : Lab} {d d' : LTerm}
    (hk : ChainCatchesUp β ℓh d d') (cd : Coherent d) (cd' : Coherent d') :
    ChainCatchesUp β ℓh (lsubst z u d) (lsubst z u d') := by
  obtain ⟨e, n, g⟩ := hk
  obtain ⟨E, nE, sE⟩ := RProjection.reflTransGen_normStep_subst (z := z) cu n cd
  have g' := g.subst (z := z) cu hW cd'
  refine ⟨E, nE, ?_⟩
  have sE' : Sim β (lsubst z u e) E := (Sim.equivalence β).symm sE
  rcases sE' with h | h
  · rw [← h]; exact g'
  · exact g'.tail (.inl (.inr h)) (g'.last.sim sE)

end Subst

/-! ## `DupPair` expanded into `NormStepAt` and one `DupStep` from a `Wf` source -/

/-- The `DupPair` expansion at a position whose label is the index `α` of the doubling. -/
theorem dupPair_core (α : List Bool) : ∀ X : LTerm, Wf (.fin α) X →
    ∃ X₁ e, ReflTransGen (NormStepAt (.fin α)) X X₁ ∧ (X₁ = e ∨ CStep DupStep (.fin α) X₁ e) ∧
      ReflTransGen (NormStepAt (.fin α)) (.pair α X X) e := by
  have hT : Lab.fin α ≠ .T := by simp
  have np : ∀ X : LTerm, (∀ γ a b, X ≠ .pair γ a b) →
      ∃ X₁ e, ReflTransGen (NormStepAt (.fin α)) X X₁ ∧ (X₁ = e ∨ CStep DupStep (.fin α) X₁ e) ∧
        ReflTransGen (NormStepAt (.fin α)) (.pair α X X) e :=
    fun X hX => ⟨X, _, .refl, .inr (.root hT (.mk (List.prefix_refl α) hX)), .refl⟩
  intro X
  induction X with
  | bvar i => intro _; exact np _ (by intro _ _ _ h; cases h)
  | fvar x => intro _; exact np _ (by intro _ _ _ h; cases h)
  | abs t _ => intro _; exact np _ (by intro _ _ _ h; cases h)
  | app t u _ _ => intro _; exact np _ (by intro _ _ _ h; cases h)
  | D | F | S => intro _; exact np _ (by intro _ _ _ h; cases h)
  | pair γ A B ihA ihB =>
    intro hw
    have hγ : γ <+: α := hw.1.resolve_left hT
    have wA : Wf (.fin (γ ++ [false])) A := by have := hw.2.1; rwa [compLab_of hT] at this
    have wB : Wf (.fin (γ ++ [true])) B := by have := hw.2.2; rwa [compLab_of hT] at this
    have c0 : compLab α false (.fin α) = .fin (α ++ [false]) := compLab_of hT α false
    have c1 : compLab α true (.fin α) = .fin (α ++ [true]) := compLab_of hT α true
    by_cases hga : γ = α
    · subst hga
      refine ⟨_, _, .refl, .inl rfl, ?_⟩
      refine (RProjection.reflTransGen_normStep_pairL (.single ?_)).trans
          (RProjection.reflTransGen_normStep_pairR (.single ?_))
      · rw [c0]; simpa using RProjection.normStepAt_cancel (ℓ := .fin (γ ++ [false])) (i := false)
          (List.prefix_refl _) A B
      · rw [c1]; simpa using RProjection.normStepAt_cancel (ℓ := .fin (γ ++ [true])) (i := true)
          (List.prefix_refl _) A B
    · obtain ⟨k, hk⟩ := RProjection.exists_next hγ hga
      have hk0 : Pre (γ ++ [k]) (.fin (α ++ [false])) :=
        List.IsPrefix.trans hk (List.prefix_append _ _)
      have hk1 : Pre (γ ++ [k]) (.fin (α ++ [true])) :=
        List.IsPrefix.trans hk (List.prefix_append _ _)
      have col : ∀ Y : LTerm, Y = (if k then B else A) →
          ReflTransGen (NormStepAt (.fin α)) (.pair α (.pair γ A B) (.pair γ A B))
              (.pair α Y Y) := by
        rintro Y rfl
        refine (RProjection.reflTransGen_normStep_pairL (.single ?_)).trans
            (RProjection.reflTransGen_normStep_pairR (.single ?_))
        · rw [c0]; exact RProjection.normStepAt_cancel hk0 A B
        · rw [c1]; exact RProjection.normStepAt_cancel hk1 A B
      have st : NormStepAt (.fin α) (.pair γ A B) (if k then B else A) :=
        RProjection.normStepAt_cancel (ℓ := .fin α) hk A B
      cases k with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at st col
        obtain ⟨X₁, e, n, p, m⟩ := ihA (wf_mono wA (RProjection.labLe_fin hk))
        exact ⟨X₁, e, .head st n, p, (col A rfl).trans m⟩
      | true =>
        simp only [ite_true] at st col
        obtain ⟨X₁, e, n, p, m⟩ := ihB (wf_mono wB (RProjection.labLe_fin hk))
        exact ⟨X₁, e, .head st n, p, (col B rfl).trans m⟩

/-- **`DupPair` expansion**: a `DupPair` step `a → b` from a `Coherent` term `Wf` at `β` is undone
by `NormStepAt` on the target `b`, after `NormStepAt` and at most one `DupStep` on the source. -/
theorem dupPair_expand : ∀ {β : Lab} {a b : LTerm}, CStep DupPair β a b → Coherent a → Wf β a →
    ∃ a₁ e, ReflTransGen (NormStepAt β) a a₁ ∧ (a₁ = e ∨ CStep DupStep β a₁ e) ∧
      ReflTransGen (NormStepAt β) b e := by
  intro β a b h
  induction h with
  | @root β a b hβ r =>
    intro _ _
    cases r with
    | @mk α γ A B hpre hw =>
      by_cases hc : ∃ i, Pre (α ++ [i]) β
      · obtain ⟨i, hi⟩ := hc
        refine ⟨_, _, .refl, .inl rfl, .single ?_⟩
        simpa using RProjection.normStepAt_cancel hi (.pair γ A B) (.pair γ A B)
      · obtain rfl := pre_label hpre hc
        exact dupPair_core α _ hw
  | @abs L β t t' hs ih =>
    intro ca hw
    obtain ⟨L₀, hL₀⟩ := ca.abs_inv
    fresh z ∉ L ∪ L₀ ∪ LTerm.fv t ∪ LTerm.fv t' with ⟨zL, zL₀, zt, zt'⟩
    have co := hL₀ z zL₀
    obtain ⟨a₁, e, n, p, m⟩ := ih z zL co ((wf_openRec 0 z t _).2 hw.2)
    have la₁ : a₁.lc := (coherent_of_reflTransGen n co).lc
    have co' : Coherent (openTerm t' (.fvar z)) := coherent_dupPair (hs z zL) co
    have le : e.lc := (coherent_of_reflTransGen m co').lc
    refine ⟨.abs (LabRename.closeRec 0 z a₁), .abs (LabRename.closeRec 0 z e),
      reflTransGen_normStep_abs_close zt co.lc n, ?_, reflTransGen_normStep_abs_close zt' co'.lc m⟩
    exact p.imp (by rintro rfl; rfl) fun p => cStep_abs_close (fun z y _ _ _ h => dupStep_rn z y h)
      (fv_closeRec z a₁ 0) le (by rw [openTerm_close la₁]; exact p)
  | @appL β t t' u _ ih =>
    intro ca hw
    obtain ⟨a₁, e, n, p, m⟩ := ih (Coherent.app_inv ca).1 hw.2.1
    exact ⟨.app a₁ u, .app e u, reflTransGen_map (fun w => .app w u) (fun _ _ h => .appL h) n,
      p.imp (by rintro rfl; rfl) .appL,
      reflTransGen_map (fun w => .app w u) (fun _ _ h => .appL h) m⟩
  | @appR β t u u' _ ih =>
    intro ca hw
    obtain ⟨a₁, e, n, p, m⟩ := ih (Coherent.app_inv ca).2 hw.2.2
    exact ⟨.app t a₁, .app t e, reflTransGen_map (fun w => .app t w) (fun _ _ h => .appR h) n,
      p.imp (by rintro rfl; rfl) .appR,
      reflTransGen_map (fun w => .app t w) (fun _ _ h => .appR h) m⟩
  | @pairL β α x x' y _ ih =>
    intro ca hw
    obtain ⟨-, cx, -⟩ := ca.pair_inv
    obtain ⟨a₁, e, n, p, m⟩ := ih cx hw.2.1
    exact ⟨.pair α a₁ y, .pair α e y, RProjection.reflTransGen_normStep_pairL n,
      p.imp (by rintro rfl; rfl) .pairL, RProjection.reflTransGen_normStep_pairL m⟩
  | @pairR β α x y y' _ ih =>
    intro ca hw
    obtain ⟨-, -, cy⟩ := ca.pair_inv
    obtain ⟨a₁, e, n, p, m⟩ := ih cy hw.2.2
    exact ⟨.pair α x a₁, .pair α x e, RProjection.reflTransGen_normStep_pairR n,
      p.imp (by rintro rfl; rfl) .pairR, RProjection.reflTransGen_normStep_pairR m⟩

/-! ## `ChainCatchesUp → BridgeCatchesUp` -/

lemma reflTransGen_baseBridgeStep_of_normStep {a b : LTerm}
    (h : ReflTransGen (NormStepAt .nil) a b) :
    ReflTransGen PProjection.BaseBridgeStep a b :=
  reflTransGen_mono (fun _ _ h => .inl h) h

/-- A `MoveAll` step at `.nil` from a coherent `Wf` term is a `PProjection.BridgeStep` step. -/
theorem moveAll_bridgeStep {a b : LTerm} (h : MoveAll .nil a b) (ca : Coherent a) (hw : Wf .nil a) :
    PProjection.BridgeStep a b := by
  rcases h with ((h | h) | h) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inr (.inr ⟨h, hw⟩)))
  · exact .inl (.inr (.inl h))
  · refine .inr ⟨h, ?_⟩
    obtain ⟨a₁, e, n, p, m⟩ := dupPair_expand h ca hw
    refine ⟨e, m, ?_⟩
    rcases p with rfl | p
    · exact reflTransGen_baseBridgeStep_of_normStep n
    · exact (reflTransGen_baseBridgeStep_of_normStep n).tail
        (.inr (.inr (.inr ⟨p, wf_reflTransGen_normStep n hw⟩)))

/-- **`ChainCatchesUp` at `.nil` is `BridgeCatchesUp`**: every `DupStep` of a `ChainTerm` chain has
a `Wf` source. -/
theorem chainCatchesUp_bridgeCatchesUp {ℓh : Lab} {d d' : LTerm} (h : ChainCatchesUp .nil ℓh d d')
    (cd' : Coherent d') :
    PProjection.BridgeCatchesUp d d' := by
  obtain ⟨e, n, ⟨hd', g⟩⟩ := h
  refine ⟨e, n, ?_⟩
  clear n
  have : (Coherent e ∧ Wf .nil e) ∧ ReflTransGen PProjection.BridgeStep d' e := by
    induction g with
    | refl => exact ⟨⟨cd', hd'.1⟩, .refl⟩
    | tail _ s ih =>
      obtain ⟨⟨cb, wb⟩, r⟩ := ih
      exact ⟨⟨moveAll_coherent s.1 cb, s.2.1⟩, r.tail (moveAll_bridgeStep s.1 cb wb)⟩
  exact this.2

end RProjectionPlus

end SPEta
