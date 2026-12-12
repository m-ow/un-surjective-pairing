import SPEta.RProjectionPlus.SplitDevelopment
import SPEta.RProjectionPlus.EtaCases

/-!
# `SplitDev` against one `DupStep`: statement and helpers

Statement and helpers; the induction is `Confluence.dupStepComm`. The separators (`prj_sep`,
`d_sep`) and `DupStepComm` are at `sp := true` (they create split nodes); the inversions, `abs_inv`,
`argLab_app_parSplit`, `root_case`, `ArgNormSteps` are uniform in `sp` (they are also used by the
commutation with `NormStepAt`, `RProjectionPlus.normComm`).

In this file `~` is `Sim`, `[a,b]_α` is `.pair α a b`, `↠N` is `ReflTransGen (NormStepAt β)`, `can`
is `Cancel`, `δb` is `AppDist`, and `π`, `π₀`, `π₁` are the constants `.D`, `.F`, `.S` (`π_b` is
`prj b`).

## Statement

`DupStepComm m β M d` (uniform in the tag, conclusion in the same tag `m`): for a `Coherent` source
`M`, `Wf` at `β`, with `SplitDev true m β M d` and a `DupStep` `M → M'` (`ArgDupStep`: any
`CStep DupStep β` step for `tm`; for a split tag a step inside the argument `P` of `π₀ P`, `π₁ P`,
`π P y`, `π y P`), there are `M' ↠N M''` (`ArgNormSteps`: inside the same argument for split tags),
`Wf β M''`, `SplitDev true m β M'' d'` and `ChainCatchesUp β ℓ d' d` for every head bound `ℓ` below
`argLab M β` and `argLab M' β`: the **old** development `d` reaches by a `Wf`-tracked `Chain`
(`NormStepAt`, `DupStep`, `DupPair`, `~` steps) a `NormStepAt`-reduct of the **new** one `d'`. A
short `DupStep` (index shorter than the position's label) is undone by `can` (`M'' = M`, `d' = d`).

## Helpers proved here

* `root_case`: a `DupStep` at the root of a developed term (`[M,M]_α`): short → `can`; otherwise the
  label is `fin α` and `[M,M]_α` develops to `[d,d]_α`, reached from `d` by one `DupStep` (or
  `DupPair` when `d` is a pair) from a `Wf` source (`dup_chainCatchesUp`);
* `prj_sep`, `d_sep`: the **separators**: a `DupStep` on the argument of a `π_i` redex / on the
  `π_i X` of an `LRule`/`RRule` redex creates a split node (`fsplit`, …); the development becomes
  `[d,d]` at the node's label;
* `atom_spine`, `dspine`, `head_step`: a `DupStep` on `h a` (`h ∈ {π, π₀, π₁}`), on `π a b`, or on a
  head: a step inside an argument, or (root, or on a head, then `δb`) the doubled node;
* the statement: `ArgDupStep`, `ArgNormSteps`, `ArgNormSteps.toNorm`, `DupStepComm`, `root_concl`;
* the split cases uniformly in `b : Bool` (`prj b` = `F`/`S`, `prjTag b` = `f`/`s`,
  `splitDev_split`) and the split preambles `prj_pre`, `dsplit_pre` (used by
  `Confluence.dupStepComm`, `RProjectionPlus.normComm`); likewise `dApp b`, `sideTag b`,
  `splitDev_dsplit`, `splitDev_dbase` for the `LRule`/`RRule` cases.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace RProjectionPlus

variable {sp : Bool}

open LabTerm LTerm LabSys LabRename Relation RProjectionPlus
open RProjection (MoveSim MoveAll argLab_le_reflTransGen_normStep)
open RProjectionPlus

/-! ## Small facts -/

lemma _root_.SPEta.RProjectionPlus.SplitDev.ne_T {m : Tag} {β : Lab} {a c : LTerm} (hm : m ≠ .tm)
    (h : SplitDev sp m β a c) :
    β ≠ .T := by
  cases h <;> first | assumption | exact absurd rfl hm

lemma _root_.SPEta.RProjectionPlus.SplitDev.f_inv {β : Lab} {M d : LTerm}
    (h : SplitDev sp .f β M d) :
    ∃ P, M = .app .F P := by
  cases h <;> exact ⟨_, rfl⟩

lemma _root_.SPEta.RProjectionPlus.SplitDev.s_inv {β : Lab} {M d : LTerm}
    (h : SplitDev sp .s β M d) :
    ∃ P, M = .app .S P := by
  cases h <;> exact ⟨_, rfl⟩

lemma _root_.SPEta.RProjectionPlus.SplitDev.l_inv {β : Lab} {M d : LTerm}
    (h : SplitDev sp .l β M d) :
    ∃ P y, M = .app (.app .D P) y ∧ β.head = some false := by
  cases h with
  | lbase _ hh => exact ⟨_, _, rfl, hh⟩
  | lsplit sq _ hh => exact ⟨_, _, rfl, hh⟩

lemma _root_.SPEta.RProjectionPlus.SplitDev.r_inv {β : Lab} {M d : LTerm}
    (h : SplitDev sp .r β M d) :
    ∃ y P, M = .app (.app .D y) P ∧ β.head = some true := by
  cases h with
  | rbase _ hh => exact ⟨_, _, rfl, hh⟩
  | rsplit sq _ hh => exact ⟨_, _, rfl, hh⟩

lemma appDist_step {β : Lab} (hβ : β ≠ .T) {α : List Bool} {a b r : LTerm} :
    NormStepAt β (.app (.pair α a b) r) (.pair α (.app a r) (.app b r)) :=
  .root hβ (.inl (.inr (.inl .mk)))

lemma cancel_dup {β : Lab} (hβ : β ≠ .T) {α : List Bool} {i : Bool} (hi : Pre (α ++ [i]) β)
    (X : LTerm) : NormStepAt β (.pair α X X) X := by
  have h := Cancel.mk (β := β) (a₀ := X) (a₁ := X) i hi
  rw [ite_self] at h
  exact .root hβ (.inl (.inl h))

/-- After a `DupStep` at a head and `δb`, an application reaches the doubled application. -/
lemma reflTransGen_appDist_app {β : Lab} (hβ : β ≠ .T) {α : List Bool} {t t₁ u : LTerm}
    (h : ReflTransGen (NormStepAt β) t₁ (.pair α t t)) :
    ReflTransGen (NormStepAt β) (.app t₁ u) (.pair α (.app t u) (.app t u)) :=
  (reflTransGen_map (fun w => .app w u) (fun _ _ s => .appL s) h).tail (appDist_step hβ)

lemma pre_of_fin {α : List Bool} : Pre α (.fin α) := List.prefix_refl α

/-! ## Spines -/

/-- A `DupStep` on `h a`, `h ∈ {π, π₀, π₁}`: inside `a`, or (root, or on `h`, then `δb`) to the
doubled node. -/
theorem atom_spine {ℓ : Lab} {h a X : LTerm} (hh : h = .D ∨ h = .F ∨ h = .S)
    (hs : CStep DupStep ℓ (.app h a) X) :
    (∃ α, Pre α ℓ ∧ ¬ FixedHead X ∧ X ≠ .D ∧
      ReflTransGen (NormStepAt ℓ) X (.pair α (.app h a) (.app h a))) ∨
    (∃ a', X = .app h a' ∧ CStep DupStep (argLab h ℓ) a a') := by
  have hℓ : ℓ ≠ .T := CStep.ne_T hs
  cases hs with
  | root _ r =>
    cases r with
    | mk hp _ => exact .inl ⟨_, hp, by simp [FixedHead], by simp, .refl⟩
  | appL s =>
    left
    rcases hh with rfl | rfl | rfl <;>
    · cases s with
      | root _ r =>
        cases r with
        | mk hp _ => exact ⟨_, hp, by simp [FixedHead], by simp, .single (appDist_step hℓ)⟩
  | appR s => exact .inr ⟨_, rfl, s⟩

/-- A `DupStep` on `π a b`: to the doubled node (at the root, or on `π a` then `δb`), or inside `a`,
or inside `b`. -/
theorem dspine {ℓ : Lab} {a b X : LTerm} (hs : CStep DupStep ℓ (.app (.app .D a) b) X) :
    (∃ α, Pre α ℓ ∧ ¬ FixedHead X ∧
      ReflTransGen (NormStepAt ℓ) X (.pair α (.app (.app .D a) b) (.app (.app .D a) b))) ∨
    (∃ a', X = .app (.app .D a') b ∧ CStep DupStep ℓ.piFst a a') ∨
    (∃ b', X = .app (.app .D a) b' ∧ CStep DupStep ℓ.piSnd b b') := by
  have hℓ : ℓ ≠ .T := CStep.ne_T hs
  cases hs with
  | root _ r =>
    cases r with
    | mk hp _ => exact .inl ⟨_, hp, by simp [FixedHead], .refl⟩
  | appL s =>
    rcases atom_spine (.inl rfl) s with ⟨α, hp, _, hD, n⟩ | ⟨a', rfl, s'⟩
    · exact .inl ⟨α, hp, RProjectionPlus.not_fixed_app hD, reflTransGen_appDist_app hℓ n⟩
    · exact .inr (.inl ⟨a', rfl, s'⟩)
  | appR s => exact .inr (.inr ⟨_, rfl, s⟩)

/-! ## The two projection splits, uniformly in `b : Bool` (`F`/`fsplit` and `S`/`ssplit`) -/

/-- The projection `π_b`: `F` for `false`, `S` for `true`. -/
def prj : Bool → LTerm
  | false => .F
  | true => .S

/-- The split tag of `π_b`: `f` for `false`, `s` for `true`. -/
def prjTag : Bool → Tag
  | false => .f
  | true => .s

/-- The component labels of the split pair `[P₀,P₁]_{bγ}` under `π_b`. -/
lemma compLab_split {β : Lab} (hβ : β ≠ .T) (b : Bool) (γ : List Bool) (j : Bool) :
    compLab (b :: γ) j (β.cons b) = (Lab.fin (γ ++ [j])).cons b := by
  rw [compLab_of (Lab.cons_ne_T b hβ)]; rfl

lemma coherent_prj (b : Bool) : Coherent (prj b) := by cases b <;> constructor

lemma not_fixed_prj (b : Bool) (P : LTerm) : ¬ FixedHead (.app (prj b) P) := by
  cases b <;> simp [prj, FixedHead]

lemma wf_prj {b : Bool} {β : Lab} {Q : LTerm} :
    Wf β (.app (prj b) Q) ↔ Every WfAt (β.cons b) Q := by
  cases b <;> exact ⟨fun h => h.2.2, fun h => ⟨trivial, trivial, h⟩⟩

/-- `fsplit` / `ssplit`. -/
lemma splitDev_split (b : Bool) {β : Lab} {γ : List Bool} {P₀ P₁ R₀ R₁ : LTerm} (sq : sp = true)
    (hβ : β ≠ .T) (c : Conv (erase P₀) (erase P₁))
    (h0 : SplitDev sp (prjTag b) (.fin (γ ++ [false])) (.app (prj b) P₀) R₀)
    (h1 : SplitDev sp (prjTag b) (.fin (γ ++ [true])) (.app (prj b) P₁) R₁) :
    SplitDev sp (prjTag b) β (.app (prj b) (.pair (b :: γ) P₀ P₁)) (.pair γ R₀ R₁) := by
  cases b
  exacts [.fsplit sq hβ c h0 h1, .ssplit sq hβ c h0 h1]

/-! ## Doubling the development -/

/-- A pair of copies at its own label is `Wf`. -/
lemma wf_dup {w : List Bool} {X : LTerm} (wX : Wf (.fin w) X) : Wf (.fin w) (.pair w X X) := by
  have hβ : (Lab.fin w) ≠ .T := by simp
  exact ⟨.inr pre_of_fin, wf_mono wX (by rw [compLab_of hβ]; exact labLe_snoc w false),
    wf_mono wX (by rw [compLab_of hβ]; exact labLe_snoc w true)⟩

/-- `[d,d]_w` from `d`: one `DupStep` (or `DupPair`) from a `Wf` source, at the label `fin w`. -/
lemma dup_chainCatchesUp {w : List Bool} {d : LTerm} (wd : Wf (.fin w) d) :
    ChainCatchesUp (.fin w) .nil (.pair w d d) d := by
  have hβ : (Lab.fin w) ≠ .T := by simp
  have wp : Wf (.fin w) (.pair w d d) := wf_dup wd
  refine ⟨.pair w d d, .refl, Chain.single (chainTerm_nil wd) ?_ (chainTerm_nil wp)⟩
  by_cases hp : ∃ γ a b, d = .pair γ a b
  · obtain ⟨γ, a, b, rfl⟩ := hp
    exact .inr (.root hβ (.mk pre_of_fin wd))
  · have hp' : ∀ γ a b, d ≠ .pair γ a b := fun γ a b e => hp ⟨γ, a, b, e⟩
    exact .inl (.inl (.inr (.root hβ (.mk pre_of_fin hp'))))

/-- **A `DupStep` at the root** of a developed term. -/
theorem root_case {β : Lab} (hβ : β ≠ .T) {M d : LTerm} (h : ParSplit sp β M d) (wM : Wf β M)
    {α : List Bool} (hp : Pre α β) : ∃ M'' d', ReflTransGen (NormStepAt β) (.pair α M M) M'' ∧
      ParSplit sp β M'' d' ∧ ChainCatchesUp β .nil d' d ∧ Wf β M'' := by
  have wd : Wf β d := h.wf wM
  by_cases hs : ∃ i, Pre (α ++ [i]) β
  · obtain ⟨i, hi⟩ := hs
    exact ⟨M, d, .single (cancel_dup hβ hi M), h, ChainCatchesUp.refl (chainTerm_nil wd), wM⟩
  · have e : β = .fin α := pre_label hp hs
    subst e
    refine ⟨.pair α M M, .pair α d d, .refl, ?_, dup_chainCatchesUp wd, wf_dup wM⟩
    have hj : ∀ j, ParSplit sp (compLab α j (.fin α)) M d := fun j => by
      rw [compLab_of hβ]; exact h.mono (labLe_snoc α j)
    exact .pair hβ (.refl _) (.refl _) (hj false) (hj true)

/-! ## Separators -/

/-- **Separator under `π_b`**: a `DupStep` on the argument `P` of `π_b P`. -/
theorem prj_sep (b : Bool) {β : Lab} {P d : LTerm}
    (h : SplitDev true (prjTag b) β (.app (prj b) P) d)
    (wM : Wf β (.app (prj b) P)) {α : List Bool} (hp : Pre α (β.cons b)) :
    ∃ P'' d', ReflTransGen (NormStepAt (β.cons b)) (.pair α P P) P'' ∧
      SplitDev true (prjTag b) β (.app (prj b) P'') d' ∧ ChainCatchesUp β .nil d' d ∧
      Wf β (.app (prj b) P'') := by
  have hβ := SplitDev.ne_T (by cases b <;> decide) h
  have hc : β.cons b ≠ .T := Lab.cons_ne_T b hβ
  have wd : Wf β d := h.wf wM
  by_cases hs : ∃ i, Pre (α ++ [i]) (β.cons b)
  · obtain ⟨i, hi⟩ := hs
    exact ⟨P, d, .single (cancel_dup hc hi P), h, ChainCatchesUp.refl (chainTerm_nil wd), wM⟩
  · have e : β.cons b = .fin α := pre_label hp hs
    cases β with
    | T => exact absurd rfl hβ
    | fin w =>
      simp only [Lab.cons, Lab.fin.injEq] at e
      subst e
      refine ⟨.pair (b :: w) P P, .pair w d d, .refl, ?_, dup_chainCatchesUp wd,
        wf_prj.2 (wf_dup (wf_prj.1 wM))⟩
      exact splitDev_split b rfl hβ (.refl _) (h.mono_of_ne_T (labLe_snoc w false) (by simp))
        (h.mono_of_ne_T (labLe_snoc w true) (by simp))

/-! ## More small facts -/

lemma _root_.SPEta.RProjectionPlus.SplitDev.abs_inv {β : Lab} {s w : LTerm} (hβ : β ≠ .T)
    (h : ParSplit sp β (.abs s) w) :
    ∃ s', w = .abs s' ∧ ∃ L : Finset ℕ,
      ∀ x ∉ L, ParSplit sp β (openTerm s (.fvar x)) (openTerm s' (.fvar x)) := by
  cases h with
  | tpos => exact absurd rfl hβ
  | abs L _ _ _ h => exact ⟨_, rfl, L, h⟩
  | dev hm h' => cases h' <;> exact absurd rfl hm

lemma argLab_app_parSplit {β : Lab} (hβ : β ≠ .T) {t t' : LTerm} (h : ParSplit sp β t t')
    (u v : LTerm) :
    LabLe (argLab (.app t u) β) (argLab (.app t' v) β) := by
  by_cases ht : t = .D
  · subst ht
    cases h with
    | tpos => exact absurd rfl hβ
    | D => exact LabLe.refl _
    | dev hm h' => exact (h'.not_tm_D hm).elim
  · rw [RProjectionPlus.argLab_ne_T_of hβ (RProjectionPlus.not_fixed_app ht)]; exact LabLe.nil_le _

/-- A `DupStep` on a head: the argument label does not drop, or the head is re-rooted by `δb`. -/
theorem head_step {β : Lab} {t t₁ : LTerm} (hs : CStep DupStep β t t₁) :
    LabLe (argLab t β) (argLab t₁ β) ∨
      ∃ α, Pre α β ∧ t₁ ≠ .D ∧ ReflTransGen (NormStepAt β) t₁ (.pair α t t) := by
  have hβ : β ≠ .T := CStep.ne_T hs
  by_cases hf : FixedHead t
  · cases t with
    | D | F | S => cases hs with
      | root _ r => cases r with
        | mk hp _ => exact .inr ⟨_, hp, by simp, .refl⟩
    | app f x =>
      cases f with
      | D =>
        cases hs with
        | root _ r => cases r with
          | mk hp _ => exact .inr ⟨_, hp, by simp, .refl⟩
        | appL s => cases s with
          | root _ r => cases r with
            | mk hp _ => exact .inr ⟨_, hp, by simp, .single (appDist_step hβ)⟩
        | appR s => left; rw [argLab_app_eq .D x _ β]; exact LabLe.refl _
      | _ => simp [FixedHead] at hf
    | _ => simp [FixedHead] at hf
  · left; rw [RProjectionPlus.argLab_ne_T_of hβ hf]; exact LabLe.nil_le _

lemma app_bound {β ℓ : Lab} {t t₁ u : LTerm} (hs : CStep DupStep β t t₁)
    (h1 : LabLe ℓ (argLab (.app t u) β)) (h2 : LabLe ℓ (argLab (.app t₁ u) β)) : LabLe ℓ .nil := by
  have hβ : β ≠ .T := CStep.ne_T hs
  by_cases ht : t = .D
  · subst ht
    cases hs with
    | root _ r => cases r; rwa [RProjectionPlus.argLab_ne_T_of hβ (by simp [FixedHead])] at h2
  · rwa [RProjectionPlus.argLab_ne_T_of hβ (RProjectionPlus.not_fixed_app ht)] at h1

/-! ## The statement `DupStepComm` -/

/-- A relation `r` on the argument a tag works in: `r` itself for `tm`; for a split tag, `r` inside
the argument `P` of `π₀ P`, `π₁ P`, `π P y`, `π y P` (at the argument's label). -/
def ArgRel (r : Lab → LTerm → LTerm → Prop) : Tag → Lab → LTerm → LTerm → Prop
  | .tm, β, M, M' => r β M M'
  | .f, β, M, M' => ∃ P P', M = .app .F P ∧ M' = .app .F P' ∧ r (β.cons false) P P'
  | .s, β, M, M' => ∃ P P', M = .app .S P ∧ M' = .app .S P' ∧ r (β.cons true) P P'
  | .l, β, M, M' => ∃ P P' y, M = .app (.app .D P) y ∧ M' = .app (.app .D P') y ∧ r β.piFst P P'
  | .r, β, M, M' => ∃ y P P', M = .app (.app .D y) P ∧ M' = .app (.app .D y) P' ∧ r β.piSnd P P'

/-- The `DupStep`s handled for each tag (`ArgRel` of `CStep DupStep`). -/
abbrev ArgDupStep : Tag → Lab → LTerm → LTerm → Prop := ArgRel (CStep DupStep)

/-- The `NormStepAt` paths that follow, in the same argument (`ArgRel` of `NormStepAt` paths). -/
abbrev ArgNormSteps : Tag → Lab → LTerm → LTerm → Prop :=
  ArgRel fun β => ReflTransGen (NormStepAt β)

lemma ArgNormSteps.toNorm : ∀ {m : Tag} {β : Lab} {M M' : LTerm}, ArgNormSteps m β M M' →
    ReflTransGen (NormStepAt β) M M'
  | .tm, _, _, _, h => h
  | .f, _, _, _, ⟨_, _, rfl, rfl, n⟩ => reflTransGen_map (fun w => .app .F w)
      (fun _ _ s => .appR s) n
  | .s, _, _, _, ⟨_, _, rfl, rfl, n⟩ => reflTransGen_map (fun w => .app .S w)
      (fun _ _ s => .appR s) n
  | .l, _, _, _, ⟨_, _, y, rfl, rfl, n⟩ =>
    reflTransGen_map (fun w => .app (.app .D w) y) (fun _ _ s => .appL (.appR s)) n
  | .r, _, _, _, ⟨y, _, _, rfl, rfl, n⟩ =>
    reflTransGen_map (fun w => .app (.app .D y) w) (fun _ _ s => .appR s) n

/-- Commutation of a derivation of tag `m` with a `DupStep`: after the `DupStep` and some
`NormStepAt` steps, a derivation of the same tag, whose target `d'` is related to the old target `d`
by `ChainCatchesUp` (`d` chains, by `Wf`-tracked `NormStepAt`/`DupStep`/`DupPair`/`~` steps, to a
`NormStepAt`-reduct of `d'`), with any head bound below the argument labels of the source before and
after the step; and the new source `M''` is `Wf` at `β`. -/
def DupStepComm (m : Tag) (β : Lab) (M d : LTerm) : Prop :=
  Coherent M → Wf β M → ∀ M', ArgDupStep m β M M' → ∃ M'' d', ArgNormSteps m β M' M'' ∧
      SplitDev true m β M'' d' ∧
    (∀ ℓ, LabLe ℓ (argLab M β) → LabLe ℓ (argLab M' β) → ChainCatchesUp β ℓ d' d) ∧ Wf β M''

lemma root_concl {β : Lab} (hβ : β ≠ .T) {M d M' : LTerm} (h : ParSplit sp β M d) (wM : Wf β M)
    {α : List Bool} (hp : Pre α β) (hf : ¬ FixedHead M')
    (n : ReflTransGen (NormStepAt β) M' (.pair α M M)) :
    ∃ M'' d', ArgNormSteps .tm β M' M'' ∧ SplitDev sp .tm β M'' d' ∧
      (∀ ℓ, LabLe ℓ (argLab M β) → LabLe ℓ (argLab M' β) → ChainCatchesUp β ℓ d' d) ∧ Wf β M'' := by
  obtain ⟨M'', d', n', p, k, w⟩ := root_case hβ h wM hp
  refine ⟨M'', d', n.trans n', p, fun ℓ _ h2 => k.weaken ?_, w⟩
  rwa [RProjectionPlus.argLab_ne_T_of hβ hf] at h2

/-! ## The argument predicates of `π_b` -/

lemma argDupStep_prj {b : Bool} {β : Lab} {M M' : LTerm} :
    ArgDupStep (prjTag b) β M M' ↔
      ∃ P P', M = .app (prj b) P ∧ M' = .app (prj b) P' ∧ CStep DupStep (β.cons b) P P' := by
  cases b <;> rfl

lemma argNormSteps_prj {b : Bool} {β : Lab} {M M' : LTerm} :
    ArgNormSteps (prjTag b) β M M' ↔ ∃ P P', M = .app (prj b) P ∧ M' = .app (prj b) P' ∧
      ReflTransGen (NormStepAt (β.cons b)) P P' := by
  cases b <;> rfl

/-! ## Split preambles (shared by `Confluence.dupStepComm` and `RProjectionPlus.normComm`) -/

/-- Shape facts of `π_b [P₀,P₁]_{bγ}` at `β`: the component labels, `Wf` of `π_b Q` at a component
label, and `Wf` of the pair. -/
lemma prj_pre {β : Lab} (hβ : β ≠ .T) {b : Bool} {γ : List Bool} {P₀ P₁ : LTerm}
    (wM : Wf β (.app (prj b) (.pair (b :: γ) P₀ P₁))) :
    (∀ j, compLab (b :: γ) j (β.cons b) = (Lab.fin (γ ++ [j])).cons b) ∧
    (∀ j (Q : LTerm), Every WfAt (compLab (b :: γ) j (β.cons b)) Q →
      Wf (.fin (γ ++ [j])) (.app (prj b) Q)) ∧
    Every WfAt (β.cons b) (.pair (b :: γ) P₀ P₁) :=
  ⟨compLab_split hβ b γ, fun j Q h => wf_prj.2 (by rw [compLab_split hβ] at h; exact h),
    wf_prj.1 wM⟩

/-! ## The two sides of `π`, uniformly in `b : Bool` (the `LRule` and `RRule` cases) -/

/-- `π K y` for `false`, `π y K` for `true`: the argument `K` on side `b`. -/
def dApp : Bool → LTerm → LTerm → LTerm
  | false, K, y => .app (.app .D K) y
  | true, K, y => .app (.app .D y) K

/-- The split tag of side `b`: `l` for `false`, `r` for `true`. -/
def sideTag : Bool → Tag
  | false => .l
  | true => .r

/-- The label of the argument on side `b` of a `π` at `β`. -/
def sideLab : Bool → Lab → Lab
  | false, β => β.piFst
  | true, β => β.piSnd

lemma dApp_inj {b : Bool} {K K' y y' : LTerm} :
    dApp b K y = dApp b K' y' ↔ K = K' ∧ y = y' := by
  cases b <;> simp [dApp, and_comm]

lemma not_fixed_dApp (b : Bool) (K y : LTerm) : ¬ FixedHead (dApp b K y) := by
  cases b <;> simp [dApp, FixedHead]

lemma coherent_dApp {b : Bool} {K y : LTerm} : Coherent (dApp b K y) ↔ Coherent K ∧ Coherent y := by
  cases b
  · exact ⟨fun h => ⟨h.app_inv.1.app_inv.2, h.app_inv.2⟩, fun h => .app (.app .D h.1) h.2⟩
  · exact ⟨fun h => ⟨h.app_inv.2, h.app_inv.1.app_inv.2⟩, fun h => .app (.app .D h.2) h.1⟩

lemma wf_dApp {b : Bool} {β : Lab} {K y : LTerm} :
    Wf β (dApp b K y) ↔ Every WfAt (sideLab b β) K ∧ Every WfAt (sideLab (!b) β) y := by
  cases b
  · exact ⟨fun h => ⟨h.2.1.2.2, h.2.2⟩, fun h => ⟨trivial, ⟨trivial, trivial, h.1⟩, h.2⟩⟩
  · exact ⟨fun h => ⟨h.2.2, h.2.1.2.2⟩, fun h => ⟨trivial, ⟨trivial, trivial, h.2⟩, h.1⟩⟩

/-- `lsplit` / `rsplit`. -/
lemma splitDev_dsplit (b : Bool) {β : Lab} {γ : List Bool} {y P₀ P₁ R₀ R₁ : LTerm} (sq : sp = true)
    (hβ : β ≠ .T) (hh : β.head = some b) (c : Conv (erase P₀) (erase P₁))
    (h0 : SplitDev sp (sideTag b) (.fin (b :: γ ++ [false])) (dApp b P₀ y) R₀)
    (h1 : SplitDev sp (sideTag b) (.fin (b :: γ ++ [true])) (dApp b P₁ y) R₁) :
    SplitDev sp (sideTag b) β (dApp b (.pair γ P₀ P₁) y) (.pair (b :: γ) R₀ R₁) := by
  cases b
  exacts [.lsplit sq hβ hh c h0 h1, .rsplit sq hβ hh c h0 h1]

lemma argDupStep_side {b : Bool} {β : Lab} {M M' : LTerm} :
    ArgDupStep (sideTag b) β M M' ↔ ∃ P P' y, M = dApp b P y ∧ M' = dApp b P' y ∧
      CStep DupStep (sideLab b β) P P' := by
  cases b
  · rfl
  · exact ⟨fun ⟨y, P, P', h⟩ => ⟨P, P', y, h⟩, fun ⟨P, P', y, h⟩ => ⟨y, P, P', h⟩⟩

lemma argNormSteps_side {b : Bool} {β : Lab} {M M' : LTerm} :
    ArgNormSteps (sideTag b) β M M' ↔ ∃ P P' y, M = dApp b P y ∧ M' = dApp b P' y ∧
      ReflTransGen (NormStepAt (sideLab b β)) P P' := by
  cases b
  · rfl
  · exact ⟨fun ⟨y, P, P', h⟩ => ⟨P, P', y, h⟩, fun ⟨P, P', y, h⟩ => ⟨y, P, P', h⟩⟩

lemma sideLab_head (b : Bool) {β : Lab} (hβ : β ≠ .T) (hh : β.head = some b) :
    sideLab b β = β.tail := by
  cases b <;> simp [sideLab, piFst_head hβ hh, piSnd_head hβ hh]

/-- The other side of a `π` at `β` with `β.head = some b` is `T`. -/
lemma sideLab_not (b : Bool) {β : Lab} (hβ : β ≠ .T) (hh : β.head = some b) :
    sideLab (!b) β = .T := by
  cases b <;> simp [sideLab, piFst_head hβ hh, piSnd_head hβ hh]

lemma side_cons (b : Bool) {β : Lab} (hβ : β ≠ .T) (hh : β.head = some b) :
    (sideLab b β).cons b = β := by
  rw [sideLab_head b hβ hh]; exact Lab.cons_tail hβ hh

lemma argLab_prj (b : Bool) (ℓ : Lab) : argLab (prj b) ℓ = ℓ.cons b := by cases b <;> rfl

/-- `lbase` / `rbase`. -/
lemma splitDev_dbase (b : Bool) {β : Lab} {x x' y : LTerm} (hβ : β ≠ .T) (hh : β.head = some b)
    (cy : Coherent y) (hc : Conv (erase (.app (prj (!b)) x)) (erase y))
    (hx : SplitDev sp .tm β x x') :
    SplitDev sp (sideTag b) β (dApp b (.app (prj b) x) y) x' := by
  cases b
  exacts [.lbase hβ hh cy hc hx, .rbase hβ hh cy hc hx]

/-- `fbase` / `sbase`: `π_b (π x y)` / `π_b (π y x)` develops like `x`. -/
lemma splitDev_prjBase (b : Bool) {β : Lab} {x x' y : LTerm} (hβ : β ≠ .T)
    (hx : SplitDev sp .tm β x x') (cy : Coherent y) :
    SplitDev sp (prjTag b) β (.app (prj b) (dApp b x y)) x' := by
  cases b
  exacts [.fbase hβ hx cy, .sbase hβ cy hx]

/-- The argument on side `b` of `π_b` at `β.cons b` sits at `β`. -/
lemma sideLab_cons (b : Bool) {β : Lab} (hβ : β ≠ .T) : sideLab b (β.cons b) = β := by
  cases b
  exacts [piFst_cons_false hβ, piSnd_cons_true hβ]

/-- Free variables of `dApp b K y`. -/
lemma fv_dApp (b : Bool) (K y : LTerm) : LTerm.fv (dApp b K y) = LTerm.fv K ∪ LTerm.fv y := by
  cases b <;> simp [dApp, LTerm.fv, Finset.union_comm]

/-- Inversion of `~` on `dApp b K y`. -/
lemma _root_.SPEta.LabSys.SimP.dApp_left (b : Bool) {β : Lab} {K y w : LTerm}
    (h : SimP β (dApp b K y) w) (hβ : β ≠ .T) :
    ∃ K' y', w = dApp b K' y' ∧ SimP (sideLab b β) K K' ∧ SimP (sideLab (!b) β) y y' := by
  cases b
  · obtain ⟨P, y', rfl, kP, ky⟩ := h.app_left hβ
    obtain ⟨g, K', rfl, kg, kK⟩ := kP.app_left hβ
    obtain rfl := kg.D_left hβ
    exact ⟨K', y', rfl, kK, ky⟩
  · obtain ⟨P, K', rfl, kP, kK⟩ := h.app_left hβ
    obtain ⟨g, y', rfl, kg, ky⟩ := kP.app_left hβ
    obtain rfl := kg.D_left hβ
    exact ⟨K', y', rfl, kK, ky⟩

/-- `~` on `dApp b K y`, componentwise. -/
lemma _root_.SPEta.LabSys.SimP.dApp (b : Bool) {β : Lab} {K K' y y' : LTerm} (hβ : β ≠ .T)
    (hK : SimP (sideLab b β) K K') (hy : SimP (sideLab (!b) β) y y') :
    SimP β (dApp b K y) (dApp b K' y') := by
  cases b
  exacts [.app hβ (.app hβ (.D hβ) hK) hy, .app hβ (.app hβ (.D hβ) hy) hK]

/-- A `NormStepAt` step from `dApp b K y` is inside `K` or inside `y`. -/
lemma normStep_dApp {b : Bool} {ℓ : Lab} {K y N : LTerm} (h : NormStepAt ℓ (dApp b K y) N) :
    (∃ K', N = dApp b K' y ∧ NormStepAt (sideLab b ℓ) K K') ∨
      ∃ y', N = dApp b K y' ∧ NormStepAt (sideLab (!b) ℓ) y y' := by
  cases b <;> cases h with
  | root _ r => rcases r with (h | h | h) | h <;> cases h
  | appL hs =>
    cases hs with
    | root _ r => rcases r with (h | h | h) | h <;> cases h
    | appL hs => exact (RProjection.no_step_D hs).elim
    | appR hs => first | exact .inl ⟨_, rfl, hs⟩ | exact .inr ⟨_, rfl, hs⟩
  | appR hs => first | exact .inl ⟨_, rfl, hs⟩ | exact .inr ⟨_, rfl, hs⟩

/-- A `NormStepAt` step inside the argument on side `b` of `dApp b K y`. -/
lemma normStep_dApp_left (b : Bool) {ℓ : Lab} {K K' y : LTerm}
    (h : NormStepAt (sideLab b ℓ) K K') : NormStepAt ℓ (dApp b K y) (dApp b K' y) := by
  cases b
  exacts [.appL (.appR h), .appR h]

/-- `dspine` for `dApp b K y`: a separator, or a step inside `K`, or a step inside `y`. -/
theorem dspine_dApp (b : Bool) {ℓ : Lab} {K y X : LTerm} (hs : CStep DupStep ℓ (dApp b K y) X) :
    (∃ α, Pre α ℓ ∧ ¬ FixedHead X ∧
      ReflTransGen (NormStepAt ℓ) X (.pair α (dApp b K y) (dApp b K y))) ∨
    (∃ K', X = dApp b K' y ∧ CStep DupStep (sideLab b ℓ) K K') ∨
    (∃ y', X = dApp b K y' ∧ CStep DupStep (sideLab (!b) ℓ) y y') := by
  cases b
  · exact dspine hs
  · rcases dspine hs with h | h | h
    exacts [.inl h, .inr (.inr h), .inr (.inl h)]

/-- Shape facts of `dApp b [P₀,P₁]_γ y` at `β` with `β.head = some b`: the label of the pair, the
component labels, and `Wf` of `dApp b Q y` at a component label. -/
lemma dsplit_pre (b : Bool) {β : Lab} (hβ : β ≠ .T) (hh : β.head = some b) (γ : List Bool)
    (y : LTerm) : sideLab b β = β.tail ∧
    (∀ j, compLab γ j (sideLab b β) = sideLab b (.fin (b :: γ ++ [j]))) ∧
    ∀ j (Q : LTerm), Every WfAt (compLab γ j (sideLab b β)) Q →
      Wf (.fin (b :: γ ++ [j])) (dApp b Q y) := by
  have ht : β.tail ≠ .T := Lab.tail_ne_T hβ
  have hP := sideLab_head b hβ hh
  have e : ∀ j, compLab γ j (sideLab b β) = sideLab b (.fin (b :: γ ++ [j])) := fun j => by
    rw [hP, compLab_of ht]; cases b <;> simp [sideLab, Lab.piFst, Lab.piSnd, Lab.head, Lab.tail]
  refine ⟨hP, e, fun j Q h => wf_dApp.2 ⟨e j ▸ h, ?_⟩⟩
  have : sideLab (!b) (.fin (b :: γ ++ [j])) = .T := by
    cases b <;> simp [sideLab, Lab.piFst, Lab.piSnd, Lab.head]
  rw [this]; exact RProjection.wf_T _

/-- **Separator of side `b`**: a `DupStep` on the `π_b X` of `π (π₀ X) Y` / `π Y (π₁ X)`. -/
theorem d_sep (b : Bool) {β : Lab} (hβ : β ≠ .T) (hh : β.head = some b) {P y d : LTerm}
    (h : SplitDev true (sideTag b) β (dApp b P y) d) (wM : Wf β (dApp b P y)) {α : List Bool}
    (hp : Pre α (sideLab b β)) :
    ∃ P'' d', ReflTransGen (NormStepAt (sideLab b β)) (.pair α P P) P'' ∧
      SplitDev true (sideTag b) β (dApp b P'' y) d' ∧ ChainCatchesUp β .nil d' d ∧
      Wf β (dApp b P'' y) := by
  have hT := sideLab_head b hβ hh
  have wd : Wf β d := h.wf wM
  by_cases hs : ∃ i, Pre (α ++ [i]) (sideLab b β)
  · obtain ⟨i, hi⟩ := hs
    exact ⟨P, d, .single (cancel_dup (hT ▸ Lab.tail_ne_T hβ) hi P), h,
      ChainCatchesUp.refl (chainTerm_nil wd), wM⟩
  · have e : sideLab b β = .fin α := pre_label hp hs
    obtain rfl : β = .fin (b :: α) := by rw [← side_cons b hβ hh, e]; rfl
    obtain ⟨wP, wy⟩ := wf_dApp.1 wM
    rw [e] at wP
    refine ⟨.pair α P P, .pair (b :: α) d d, .refl, ?_, dup_chainCatchesUp wd,
      wf_dApp.2 ⟨by rw [e]; exact wf_dup wP, wy⟩⟩
    exact splitDev_dsplit b rfl hβ hh (.refl _)
        (h.mono_of_ne_T (labLe_snoc (b :: α) false) (by simp))
      (h.mono_of_ne_T (labLe_snoc (b :: α) true) (by simp))

end RProjectionPlus

end SPEta
