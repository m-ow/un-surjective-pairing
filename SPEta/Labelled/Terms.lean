import SPEta.Syntax.Basic

/-!
# The labelled system: terms, labels, `erase`, and the pair rules

Concrete syntax for the labelled system on which `ValleyLemma.LabSys.HypsJ` is discharged
(transparent labels, uniform π, distribution of pairs over application and abstraction).

Notation: `[M₀,M₁]_α` is the bookkeeping pair `LTerm.pair α M₀ M₁`; `π`, `π₀`, `π₁` are `D`, `F`,
`S`; `α ≤ ℓ` is `Pre α ℓ` and `ℓ ≤ ℓ'` is `LabLe ℓ ℓ'`; `ψ` is `erase`.

* `Lab`: labels: finite 0/1 words or the top label `T` (positions labelled `T` are transient).
* `LTerm`: λπ pre-terms (locally nameless, like `PreTerm`) with bookkeeping pairs.
* `erase`: erase second components.
* `argLab`, `Every`: the label of every occurrence.
* `CStep`: a rule applied at some position, licensed by the label of that position, never under `T`.
* the rules `Cancel`, `AppDist`, `AbsDist`, `Beta`, `DupStep`, and `PairRule` (the first three).

## Main results

* `pre_label`: a finite label `β` with `α ≤ β` and no `α ++ [i] ≤ β` is `.fin α`.
* `erase_appDist`, `erase_absDist`, `DupStep.erase_eq`, `erase_cStep`: `AppDist`, `AbsDist` and
  `DupStep` keep `ψ`, at the root and at any position.
* the prefix order `LabLe` on labels (`T` on top), and monotonicity of every label-propagation
  function (`LabLe.cons`, `LabLe.piFst`, `LabLe.piSnd`, `LabLe.argLab`, `LabLe.compLab`);
* `wf_mono`: well-formed at `ℓ` gives well-formed at any `ℓ' ≥ ℓ`;
* `wf_cancel`, `wf_appDist`, `wf_absDist`: `Cancel`, `AppDist`, `AbsDist` keep well-formedness at
  the redex, and `wf_cStep`: a `HeadSafe` rule that keeps it at the redex keeps it at any position;
* `argLab_le_cStep`: a step in head position never lowers the argument's label.

The rules `LRule`, `RRule`, `EtaN` and the relation `Sim` (`~`) are in `SPEta.Labelled.System`.
-/

namespace SPEta

open PreTerm (openRec openTerm lc fv)

set_option autoImplicit false

namespace LabTerm

/-! ## Labels -/

/-- Labels: a finite word, or the top label `T`. -/
inductive Lab : Type where
  | fin : List Bool → Lab
  | T : Lab
  deriving DecidableEq, Repr

/-- The empty label `.fin []`. -/
abbrev Lab.nil : Lab := .fin []

/-- `α ≤ ℓ` for a finite word `α`: `α` is a prefix of the sequence `ℓ`. Never for `T`. -/
def Pre (α : List Bool) : Lab → Prop
  | .fin w => α <+: w
  | .T => False

/-- `iβ`: the label of `P` in `π_i P` (prepend `i`). -/
def Lab.cons (i : Bool) : Lab → Lab
  | .fin w => .fin (i :: w)
  | .T => .T

/-- First bit of a label (`none` for `.nil` and `T`). -/
def Lab.head : Lab → Option Bool
  | .fin [] => none
  | .fin (b :: _) => some b
  | .T => none

/-- A label without its first bit. -/
def Lab.tail : Lab → Lab
  | .fin [] => .fin []
  | .fin (_ :: w) => .fin w
  | .T => .T

/-- The label of `P` in `πP` / `πPQ` (uniform π): `γ` if `β = 0γ`, `T` if `β = 1γ`, `.nil` if
`β = .nil`. -/
def Lab.piFst (β : Lab) : Lab :=
  if β = .T then .T else
  match β.head with
  | none => .fin []
  | some false => β.tail
  | some true => .T

/-- The label of `Q` in `πPQ`: `T` if `β = 0γ`, `γ` if `β = 1γ`, `.nil` if `β = .nil`. -/
def Lab.piSnd (β : Lab) : Lab :=
  if β = .T then .T else
  match β.head with
  | none => .fin []
  | some false => .T
  | some true => β.tail

/-! ## Terms -/

/-- λπ pre-terms with bookkeeping pairs `[M₀,M₁]_α`. `D`, `F`, `S` are `π`, `π₀`, `π₁`. -/
inductive LTerm : Type where
  | bvar : ℕ → LTerm
  | fvar : ℕ → LTerm
  | abs : LTerm → LTerm
  | app : LTerm → LTerm → LTerm
  | D : LTerm
  | F : LTerm
  | S : LTerm
  | pair : List Bool → LTerm → LTerm → LTerm
  deriving DecidableEq, Repr

namespace LTerm

/-- Variable opening. -/
def openRec (k : ℕ) (s : LTerm) : LTerm → LTerm
  | .bvar i => if i = k then s else .bvar i
  | .fvar x => .fvar x
  | .abs t => .abs (openRec (k + 1) s t)
  | .app t u => .app (openRec k s t) (openRec k s u)
  | .D => .D
  | .F => .F
  | .S => .S
  | .pair α a b => .pair α (openRec k s a) (openRec k s b)

/-- `t ^ s`. -/
def openTerm (t s : LTerm) : LTerm := openRec 0 s t

/-- Local closure. -/
inductive lc : LTerm → Prop where
  | fvar (x : ℕ) : lc (.fvar x)
  | D : lc .D
  | F : lc .F
  | S : lc .S
  | abs (L : Finset ℕ) (t : LTerm) : (∀ x ∉ L, lc (openTerm t (.fvar x))) → lc (.abs t)
  | app {t u : LTerm} : lc t → lc u → lc (.app t u)
  | pair (α : List Bool) {a b : LTerm} : lc a → lc b → lc (.pair α a b)

end LTerm

open LTerm

/-! ## The translation ψ -/

/-- `ψ`: erase second components of bookkeeping pairs. -/
def erase : LTerm → PreTerm
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .abs t => .abs (erase t)
  | .app t u => .app (erase t) (erase u)
  | .D => .D
  | .F => .F
  | .S => .S
  | .pair _ a _ => erase a

lemma erase_openRec (s : LTerm) : ∀ (t : LTerm) (k : ℕ),
    erase (LTerm.openRec k s t) = PreTerm.openRec k (erase s) (erase t)
  | .bvar i, k => by by_cases h : i = k <;> simp [LTerm.openRec, PreTerm.openRec, erase, h]
  | .fvar _, _ => rfl
  | .abs t, k => by simp [LTerm.openRec, PreTerm.openRec, erase, erase_openRec s t (k + 1)]
  | .app t u, k => by
    simp [LTerm.openRec, PreTerm.openRec, erase, erase_openRec s t k, erase_openRec s u k]
  | .D, _ | .F, _ | .S, _ => rfl
  | .pair _ a _, k => by simp [LTerm.openRec, erase, erase_openRec s a k]

/-- `ψ` commutes with opening. -/
lemma erase_openTerm (t s : LTerm) : erase (LTerm.openTerm t s) = erase t ^ erase s :=
  erase_openRec s t 0

lemma erase_lc {t : LTerm} (h : t.lc) : PreTerm.lc (erase t) := by
  induction h with
  | fvar x => exact .fvar x
  | D => exact .D
  | F => exact .F
  | S => exact .S
  | abs L t _ ih =>
    exact .abs L (erase t) (fun x hx => by simpa [erase_openTerm, erase] using ih x hx)
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | pair _ _ _ ih1 _ => exact ih1

/-! ## Labels of occurrences -/

/-- The label of the argument `R` of `P R`, from the function `P` and the label `β` of `P R` (the
function position inherits `β`). -/
def argLab (f : LTerm) (β : Lab) : Lab :=
  match f with
  | .F => β.cons false
  | .S => β.cons true
  | .D => β.piFst
  | .app .D _ => β.piSnd
  | _ => if β = .T then .T else .nil

/-- The label of a component of `[P,Q]_α` in context `β`: `αi`, or `T` under `T`. -/
def compLab (α : List Bool) (i : Bool) (β : Lab) : Lab :=
  if β = .T then .T else .fin (α ++ [i])

/-- `P` holds at every occurrence, with the occurrence's label. -/
def Every (P : Lab → LTerm → Prop) : Lab → LTerm → Prop
  | β, .abs t => P β (.abs t) ∧ Every P β t
  | β, .app t u => P β (.app t u) ∧ Every P β t ∧ Every P (argLab t β) u
  | β, .pair α a b => P β (.pair α a b) ∧ Every P (compLab α false β) a ∧
      Every P (compLab α true β) b
  | β, t => P β t

/-- Well-formedness: every pair `[.,.]_α` at a defined label `ℓ` has `α ≤ ℓ`. -/
def WfAt (β : Lab) : LTerm → Prop
  | .pair α _ _ => β = .T ∨ Pre α β
  | _ => True

/-- If `α ≤ β` and no one-bit extension `α ++ [i]` is `≤ β`, then `β = .fin α`. -/
lemma pre_label {α : List Bool} {β : Lab} (h : Pre α β) (hn : ¬ ∃ i, Pre (α ++ [i]) β) :
    β = .fin α := by
  cases β with
  | T => exact absurd h id
  | fin w =>
    obtain ⟨u, hu⟩ := h
    cases u with
    | nil => simp at hu; rw [hu]
    | cons b u => exact absurd ⟨b, u, by simpa [List.append_assoc] using hu⟩ hn

/-! ## Steps in context -/

/-- A rule `r β t t'` (licensed by the label `β` of its redex) applied at some position. No step
under `T`. -/
inductive CStep (r : Lab → LTerm → LTerm → Prop) : Lab → LTerm → LTerm → Prop where
  | root {β : Lab} {t t' : LTerm} : β ≠ .T → r β t t' → CStep r β t t'
  | abs (L : Finset ℕ) {β : Lab} (t t' : LTerm) :
      (∀ x ∉ L, CStep r β (openTerm t (.fvar x)) (openTerm t' (.fvar x))) →
      CStep r β (.abs t) (.abs t')
  | appL {β : Lab} {t t' u : LTerm} : CStep r β t t' → CStep r β (.app t u) (.app t' u)
  | appR {β : Lab} {t u u' : LTerm} : CStep r (argLab t β) u u' →
      CStep r β (.app t u) (.app t u')
  | pairL {β : Lab} {α : List Bool} {a a' b : LTerm} : CStep r (compLab α false β) a a' →
      CStep r β (.pair α a b) (.pair α a' b)
  | pairR {β : Lab} {α : List Bool} {a b b' : LTerm} : CStep r (compLab α true β) b b' →
      CStep r β (.pair α a b) (.pair α a b')

/-! ## The rules -/

/-- Cancellation: `[M₀,M₁]_α → M_i` if `αi ≤ β`. -/
inductive Cancel : Lab → LTerm → LTerm → Prop where
  | mk {β : Lab} {α : List Bool} {a₀ a₁ : LTerm} (i : Bool) : Pre (α ++ [i]) β →
      Cancel β (.pair α a₀ a₁) (if i then a₁ else a₀)

/-- Distribution over application: `[M₀,M₁]_α R → [M₀R, M₁R]_α`. -/
inductive AppDist : Lab → LTerm → LTerm → Prop where
  | mk {β : Lab} {α : List Bool} {a₀ a₁ r : LTerm} :
      AppDist β (.app (.pair α a₀ a₁) r) (.pair α (.app a₀ r) (.app a₁ r))

/-- Distribution over abstraction: `λx.[A,B]_α → [λx.A, λx.B]_α`. -/
inductive AbsDist : Lab → LTerm → LTerm → Prop where
  | mk {β : Lab} {α : List Bool} {a b : LTerm} :
      AbsDist β (.abs (.pair α a b)) (.pair α (.abs a) (.abs b))

/-- β-reduction: `(λx.t) u → t ^ u`, for locally closed `λx.t` and `u`. -/
inductive Beta : Lab → LTerm → LTerm → Prop where
  | mk {β : Lab} {t u : LTerm} : (LTerm.abs t).lc → u.lc →
      Beta β (.app (.abs t) u) (openTerm t u)

/-- Duplication: `X → [X,X]_α` with `α ≤ β` (the label of `X`) and `X` not a pair. -/
inductive DupStep : Lab → LTerm → LTerm → Prop where
  | mk {β : Lab} {α : List Bool} {t : LTerm} : Pre α β → (∀ γ a b, t ≠ .pair γ a b) →
      DupStep β t (.pair α t t)

/-! ## ψ under the rules -/

lemma erase_appDist {β : Lab} {t t' : LTerm} (h : AppDist β t t') : erase t = erase t' := by
  cases h; rfl

lemma erase_absDist {β : Lab} {t t' : LTerm} (h : AbsDist β t t') : erase t = erase t' := by
  cases h; rfl

lemma DupStep.erase_eq {β : Lab} {t t' : LTerm} (h : DupStep β t t') : erase t = erase t' := by
  cases h; rfl

/-- Opening with a fresh variable is injective: `closeRec k x` is a left inverse. -/
lemma openRec_fvar_inj {x : ℕ} : ∀ {t t' : PreTerm} {k : ℕ}, x ∉ fv t → x ∉ fv t' →
    PreTerm.openRec k (.fvar x) t = PreTerm.openRec k (.fvar x) t' → t = t' := by
  intro t t' k h1 h2 h
  rw [← SPEta.closeRec_openRec_same x t k h1, h,
      SPEta.closeRec_openRec_same x t' k h2]

lemma openTerm_fvar_inj {x : ℕ} {t t' : PreTerm} (h1 : x ∉ fv t) (h2 : x ∉ fv t')
    (h : t ^ PreTerm.fvar x = t' ^ PreTerm.fvar x) : t = t' :=
  openRec_fvar_inj h1 h2 h

/-- A step at a position keeps `ψ` if the rule keeps `ψ` exactly. -/
lemma erase_cStep {r : Lab → LTerm → LTerm → Prop}
    (hr : ∀ β t t', r β t t' → erase t = erase t') :
    ∀ {β : Lab} {t t' : LTerm}, CStep r β t t' → erase t = erase t' := by
  intro β t t' h
  induction h with
  | root _ h => exact hr _ _ _ h
  | abs L t t' _ ih =>
    fresh x ∉ L ∪ fv (erase t) ∪ fv (erase t') with ⟨hx1, hx2, hx3⟩
    have := ih x hx1
    rw [erase_openTerm, erase_openTerm] at this
    simp only [erase]
    congr 1
    exact openTerm_fvar_inj hx2 hx3 this
  | appL _ ih => simp [erase, ih]
  | appR _ ih => simp [erase, ih]
  | pairL _ ih => simp [erase, ih]
  | pairR _ _ => rfl

/-! ## The prefix order on labels -/

lemma pre_nil {ℓ : Lab} : Pre [] ℓ ↔ ℓ ≠ .T := by
  cases ℓ <;> simp [Pre]

lemma pre_cons {b : Bool} {α : List Bool} {ℓ : Lab} :
    Pre (b :: α) ℓ ↔ ℓ.head = some b ∧ Pre α ℓ.tail := by
  cases ℓ with
  | T => simp [Pre, Lab.head]
  | fin w =>
    cases w with
    | nil => simp [Pre, Lab.head]
    | cons c w =>
      simp only [Pre, Lab.head, Lab.tail, List.cons_prefix_cons, Option.some.injEq]
      exact and_congr_left' eq_comm

lemma pre_of_prefix {γ δ : List Bool} (h : γ <+: δ) : ∀ {ℓ : Lab}, Pre δ ℓ → Pre γ ℓ
  | .fin _, hδ => h.trans hδ
  | .T, hδ => hδ

lemma ne_T_of_pre {α : List Bool} {ℓ : Lab} (h : Pre α ℓ) : ℓ ≠ .T := by
  rintro rfl; exact h

lemma compLab_of {ℓ : Lab} (hℓ : ℓ ≠ .T) (α : List Bool) (i : Bool) :
    compLab α i ℓ = .fin (α ++ [i]) := by
  simp [compLab, hℓ]

lemma Lab.tail_ne_T {ℓ : Lab} (h : ℓ ≠ .T) : ℓ.tail ≠ .T := by
  cases ℓ with
  | fin w => cases w <;> simp [Lab.tail]
  | T => exact absurd rfl h

lemma Lab.cons_ne_T {ℓ : Lab} (i : Bool) (h : ℓ ≠ .T) : ℓ.cons i ≠ .T := by
  cases ℓ <;> simp_all [Lab.cons]

lemma Lab.head_cons {ℓ : Lab} (i : Bool) (h : ℓ ≠ .T) : (ℓ.cons i).head = some i := by
  cases ℓ <;> simp_all [Lab.cons, Lab.head]

lemma Lab.tail_cons (ℓ : Lab) (i : Bool) : (ℓ.cons i).tail = ℓ := by
  cases ℓ <;> rfl

/-- A label starting with `b` is `b` consed onto its tail (labels are finite words or `T`). -/
lemma Lab.cons_tail {β : Lab} (hβ : β ≠ .T) {b : Bool} (hb : β.head = some b) :
    (β.tail).cons b = β := by
  cases β with
  | T => exact absurd rfl hβ
  | fin w =>
    cases w with
    | nil => simp [Lab.head] at hb
    | cons c w =>
      simp only [Lab.head, Option.some.injEq] at hb
      subst hb
      rfl

/-- `ℓ ≤ ℓ'`: the sequence `ℓ'` extends `ℓ`; `T` is on top. -/
def LabLe (ℓ ℓ' : Lab) : Prop := ℓ' = .T ∨ (ℓ ≠ .T ∧ ∀ α, Pre α ℓ → Pre α ℓ')

lemma LabLe.refl (ℓ : Lab) : LabLe ℓ ℓ := by
  by_cases h : ℓ = .T
  · exact .inl h
  · exact .inr ⟨h, fun _ h => h⟩

lemma LabLe.top (ℓ : Lab) : LabLe ℓ .T := .inl rfl

lemma LabLe.nil_le (ℓ' : Lab) : LabLe .nil ℓ' := by
  by_cases h : ℓ' = .T
  · exact .inl h
  · refine .inr ⟨by simp, fun α hα => ?_⟩
    have : α = [] := by simpa [Pre] using hα
    subst this
    exact pre_nil.2 h

lemma LabLe.ne_T {ℓ ℓ' : Lab} (h : LabLe ℓ ℓ') (h' : ℓ' ≠ .T) : ℓ ≠ .T := by
  rcases h with h | h
  · exact absurd h h'
  · exact h.1

lemma LabLe.trans {ℓ ℓ' ℓ'' : Lab} (h1 : LabLe ℓ ℓ') (h2 : LabLe ℓ' ℓ'') : LabLe ℓ ℓ'' := by
  rcases h2 with h2 | ⟨h2T, h2⟩
  · exact .inl h2
  · rcases h1 with h1 | ⟨h1T, h1⟩
    · exact absurd h1 h2T
    · exact .inr ⟨h1T, fun α h => h2 α (h1 α h)⟩

lemma LabLe.head_tail {ℓ ℓ' : Lab} (h : LabLe ℓ ℓ') (hT : ℓ' ≠ .T) {b : Bool}
    (hb : ℓ.head = some b) : ℓ'.head = some b ∧ LabLe ℓ.tail ℓ'.tail := by
  rcases h with h | ⟨hℓ, h⟩
  · exact absurd h hT
  refine ⟨(pre_cons.1 (h [b] (pre_cons.2 ⟨hb, pre_nil.2 (Lab.tail_ne_T hℓ)⟩))).1,
    .inr ⟨Lab.tail_ne_T hℓ, fun α hα => (pre_cons.1 (h _ (pre_cons.2 ⟨hb, hα⟩))).2⟩⟩

lemma Lab.eq_nil_of_head {ℓ : Lab} (h : ℓ ≠ .T) (hh : ℓ.head = none) : ℓ = .nil := by
  cases ℓ with
  | fin w => cases w <;> simp_all [Lab.head]
  | T => exact absurd rfl h

lemma LabLe.cons {ℓ ℓ' : Lab} (h : LabLe ℓ ℓ') (i : Bool) : LabLe (ℓ.cons i) (ℓ'.cons i) := by
  by_cases hT' : ℓ' = .T
  · subst hT'; exact .top _
  have hT := h.ne_T hT'
  refine .inr ⟨Lab.cons_ne_T i hT, fun α hα => ?_⟩
  cases α with
  | nil => exact pre_nil.2 (Lab.cons_ne_T i hT')
  | cons b α =>
    obtain ⟨h1, h2⟩ := pre_cons.1 hα
    rw [Lab.head_cons i hT] at h1
    rw [Lab.tail_cons] at h2
    refine pre_cons.2 ⟨by rw [Lab.head_cons i hT']; exact h1, ?_⟩
    rw [Lab.tail_cons]
    rcases h with h | h
    · exact absurd h hT'
    · exact h.2 _ h2

lemma LabLe.piFst {ℓ ℓ' : Lab} (h : LabLe ℓ ℓ') : LabLe ℓ.piFst ℓ'.piFst := by
  by_cases hT' : ℓ' = .T
  · subst hT'; simp only [Lab.piFst, ite_true]; exact .top _
  have hT := h.ne_T hT'
  rcases hh : ℓ.head with _ | b
  · rw [Lab.eq_nil_of_head hT hh]
    simp only [Lab.piFst, Lab.head, reduceCtorEq, ite_false]
    exact .nil_le _
  · obtain ⟨hh', ht⟩ := h.head_tail hT' hh
    cases b
    · simpa [Lab.piFst, hT, hT', hh, hh'] using ht
    · simp only [Lab.piFst, hT, hT', hh, hh', ite_false]; exact .top _

lemma LabLe.piSnd {ℓ ℓ' : Lab} (h : LabLe ℓ ℓ') : LabLe ℓ.piSnd ℓ'.piSnd := by
  by_cases hT' : ℓ' = .T
  · subst hT'; simp only [Lab.piSnd, ite_true]; exact .top _
  have hT := h.ne_T hT'
  rcases hh : ℓ.head with _ | b
  · rw [Lab.eq_nil_of_head hT hh]
    simp only [Lab.piSnd, Lab.head, reduceCtorEq, ite_false]
    exact .nil_le _
  · obtain ⟨hh', ht⟩ := h.head_tail hT' hh
    cases b
    · simp only [Lab.piSnd, hT, hT', hh, hh', ite_false]; exact .top _
    · simpa [Lab.piSnd, hT, hT', hh, hh'] using ht

lemma argLab_T (f : LTerm) : argLab f .T = .T := by
  unfold argLab
  split <;> simp [Lab.cons, Lab.piFst, Lab.piSnd]

lemma LabLe.argLab (f : LTerm) {ℓ ℓ' : Lab} (h : LabLe ℓ ℓ') :
    LabLe (argLab f ℓ) (argLab f ℓ') := by
  by_cases hT' : ℓ' = .T
  · subst hT'; rw [argLab_T]; exact .top _
  have hT := h.ne_T hT'
  unfold LabTerm.argLab
  split
  · exact h.cons false
  · exact h.cons true
  · exact h.piFst
  · exact h.piSnd
  · simp only [hT, hT', ite_false]; exact .refl _

lemma LabLe.compLab {ℓ ℓ' : Lab} (h : LabLe ℓ ℓ') (α : List Bool) (i : Bool) :
    LabLe (compLab α i ℓ) (compLab α i ℓ') := by
  by_cases hT' : ℓ' = .T
  · subst hT'; simp only [LabTerm.compLab, ite_true]; exact .top _
  simp only [LabTerm.compLab, h.ne_T hT', hT', ite_false]
  exact .refl _

/-! ## Well-formedness under `Cancel`, `AppDist`, `AbsDist` -/

/-- Well-formed: every pair `[.,.]_α` at a defined label `ℓ` has `α ≤ ℓ`. -/
def Wf (β : Lab) (t : LTerm) : Prop := Every WfAt β t

lemma WfAt.mono {ℓ ℓ' : Lab} {s : LTerm} (h : WfAt ℓ s) (hle : LabLe ℓ ℓ') : WfAt ℓ' s := by
  cases s with
  | pair α a b =>
    rcases hle with hle | ⟨hT, hle⟩
    · exact .inl hle
    · rcases h with h | h
      · exact absurd h hT
      · exact .inr (hle _ h)
  | _ => trivial

/-- **Monotonicity**: well-formedness at `ℓ` gives well-formedness at any `ℓ' ≥ ℓ`. -/
lemma wf_mono : ∀ {t : LTerm} {ℓ ℓ' : Lab}, Wf ℓ t → LabLe ℓ ℓ' → Wf ℓ' t
  | .bvar _, _, _, _, _ => trivial
  | .fvar _, _, _, _, _ => trivial
  | .D, _, _, _, _ | .F, _, _, _, _ | .S, _, _, _, _ => trivial
  | .abs _, _, _, h, hle => ⟨trivial, wf_mono h.2 hle⟩
  | .app t _, _, _, h, hle => ⟨trivial, wf_mono h.2.1 hle, wf_mono h.2.2 (hle.argLab t)⟩
  | .pair α _ _, _, _, h, hle =>
    ⟨WfAt.mono h.1 hle, wf_mono h.2.1 (hle.compLab α false), wf_mono h.2.2 (hle.compLab α true)⟩

lemma argLab_pair (α : List Bool) (a b : LTerm) (β : Lab) :
    argLab (.pair α a b) β = if β = .T then .T else .nil := rfl

/-- `AppDist` keeps well-formedness: the argument moves from `.nil` to a higher label. -/
lemma wf_appDist {β : Lab} {t t' : LTerm} (h : AppDist β t t') (hw : Wf β t) : Wf β t' := by
  cases h with
  | @mk α a₀ a₁ r =>
    obtain ⟨-, ⟨hp, ha₀, ha₁⟩, hr⟩ := hw
    have key : ∀ (i : Bool) (a : LTerm),
        LabLe (argLab (.pair α a₀ a₁) β) (argLab a (compLab α i β)) := by
      intro i a
      by_cases hβ : β = .T
      · subst hβ
        simp only [LabTerm.compLab, ite_true, argLab_T]
        exact .refl _
      · simp only [argLab_pair, hβ, ite_false]; exact .nil_le _
    exact ⟨hp, ⟨trivial, ha₀, wf_mono hr (key false a₀)⟩, ⟨trivial, ha₁, wf_mono hr (key true a₁)⟩⟩

/-- `AbsDist` keeps well-formedness (the λ-body is transparent). -/
lemma wf_absDist {β : Lab} {t t' : LTerm} (h : AbsDist β t t') (hw : Wf β t) : Wf β t' := by
  cases h with
  | mk =>
    obtain ⟨-, hp, ha, hb⟩ := hw
    exact ⟨hp, ⟨trivial, ha⟩, ⟨trivial, hb⟩⟩

/-- `Cancel` keeps well-formedness: the kept component goes from `αi` up to `β ≥ αi`. -/
lemma wf_cancel {β : Lab} {t t' : LTerm} (h : Cancel β t t') (hw : Wf β t) : Wf β t' := by
  cases h with
  | @mk α a₀ a₁ i hpre =>
    have hT := ne_T_of_pre hpre
    have hle : LabLe (compLab α i β) β := by
      simp only [LabTerm.compLab, hT, ite_false]
      exact .inr ⟨by simp, fun γ hγ => pre_of_prefix hγ hpre⟩
    cases i
    · exact wf_mono hw.2.1 hle
    · exact wf_mono hw.2.2 hle

/-! ## Lifting to steps in context -/

lemma argLab_openRec (k x : ℕ) (β : Lab) : ∀ t : LTerm,
    argLab (LTerm.openRec k (.fvar x) t) β = argLab t β
  | .bvar i => by unfold LTerm.openRec; split_ifs <;> rfl
  | .fvar _ => rfl
  | .abs _ => rfl
  | .D | .F | .S => rfl
  | .pair _ _ _ => rfl
  | .app (.bvar i) _ => by simp only [LTerm.openRec]; split_ifs <;> rfl
  | .app (.fvar _) _ => rfl
  | .app (.abs _) _ => rfl
  | .app (.app _ _) _ => rfl
  | .app .D _ => rfl
  | .app .F _ => rfl
  | .app .S _ => rfl
  | .app (.pair _ _ _) _ => rfl

lemma wf_openRec (k x : ℕ) : ∀ (t : LTerm) (β : Lab),
    Wf β (LTerm.openRec k (.fvar x) t) ↔ Wf β t
  | .bvar i, β => by
    unfold LTerm.openRec; split_ifs <;> exact ⟨fun _ => trivial, fun _ => trivial⟩
  | .fvar _, _ => Iff.rfl
  | .D, _ | .F, _ | .S, _ => Iff.rfl
  | .abs t, β => and_congr Iff.rfl (wf_openRec (k + 1) x t β)
  | .app t u, β => by
    refine and_congr Iff.rfl (and_congr (wf_openRec k x t β) ?_)
    rw [argLab_openRec]
    exact wf_openRec k x u _
  | .pair α a b, β =>
    and_congr Iff.rfl (and_congr (wf_openRec k x a _) (wf_openRec k x b _))

/-- A head that fixes the label of its argument: `π`, `π₀`, `π₁`, `π X`. -/
def FixedHead : LTerm → Prop
  | .D | .F | .S => True
  | .app .D _ => True
  | _ => False

/-- The rule never contracts a `FixedHead` (the hypothesis of `argLab_le_cStep`). True of every rule
except `DupStep`. -/
def HeadSafe (r : Lab → LTerm → LTerm → Prop) : Prop :=
  ∀ β t t', r β t t' → ¬ FixedHead t

lemma argLab_of_not_fixed {t : LTerm} (h : ¬ FixedHead t) (β : Lab) :
    argLab t β = if β = .T then .T else .nil := by
  unfold argLab
  split <;> simp_all [FixedHead]

lemma argLab_app_eq (t u u' : LTerm) (β : Lab) : argLab (.app t u) β = argLab (.app t u') β := by
  cases t <;> rfl

lemma cStep_const_false {r : Lab → LTerm → LTerm → Prop} (hr : HeadSafe r) {β : Lab}
    {c t' : LTerm} (hc : c = .D ∨ c = .F ∨ c = .S) : ¬ CStep r β c t' := by
  intro h
  cases h with
  | root _ h => exact hr _ _ _ h (by rcases hc with rfl | rfl | rfl <;> trivial)
  | _ => rcases hc with h | h | h <;> cases h

/-- A step in head position never lowers the argument's label: only `π`, `π_i`, `π X` fix a label
other than `.nil`, and no `HeadSafe` rule contracts them. -/
lemma argLab_le_cStep {r : Lab → LTerm → LTerm → Prop} (hr : HeadSafe r) :
    ∀ {β : Lab} {t t' : LTerm}, CStep r β t t' → LabLe (argLab t β) (argLab t' β) := by
  intro β t t' h
  by_cases hT : β = .T
  · subst hT; rw [argLab_T, argLab_T]; exact LabLe.refl _
  cases h with
  | root _ h =>
    rw [argLab_of_not_fixed (hr _ _ _ h)]; simp only [hT, ↓reduceIte]; exact LabLe.nil_le _
  | abs => exact LabLe.refl _
  | @appL _ t₀ t₀' u h₀ =>
    by_cases hD : t₀ = .D
    · subst hD; exact absurd h₀ (cStep_const_false hr (.inl rfl))
    · have : ¬ FixedHead (.app t₀ u) := by
        cases t₀ <;> simp_all [FixedHead]
      rw [argLab_of_not_fixed this]; simp only [hT, ↓reduceIte]; exact LabLe.nil_le _
  | appR => rw [argLab_app_eq]; exact LabLe.refl _
  | pairL => exact LabLe.refl _
  | pairR => exact LabLe.refl _

/-- A rule that keeps well-formedness at its redex keeps it at any position. -/
lemma wf_cStep {r : Lab → LTerm → LTerm → Prop} (hs : HeadSafe r)
    (hr : ∀ β t t', r β t t' → Wf β t → Wf β t') :
    ∀ {β : Lab} {t t' : LTerm}, CStep r β t t' → Wf β t → Wf β t' := by
  intro β t t' h
  induction h with
  | root _ h => exact hr _ _ _ h
  | abs L t t' _ ih =>
    intro hw
    obtain ⟨x, hx⟩ := exists_notMem_finset L
    exact ⟨trivial, (wf_openRec 0 x t' _).1 (ih x hx ((wf_openRec 0 x t _).2 hw.2))⟩
  | appL h₀ ih =>
    intro hw; exact ⟨trivial, ih hw.2.1, wf_mono hw.2.2 (argLab_le_cStep hs h₀)⟩
  | appR _ ih => intro hw; exact ⟨trivial, hw.2.1, ih hw.2.2⟩
  | pairL _ ih => intro hw; exact ⟨hw.1, ih hw.2.1, hw.2.2⟩
  | pairR _ ih => intro hw; exact ⟨hw.1, hw.2.1, ih hw.2.2⟩

/-- The pair rules `Cancel`, `AppDist`, `AbsDist`; `LabSys.NormRule` adds `EtaN`. -/
def PairRule (β : Lab) (t t' : LTerm) : Prop := Cancel β t t' ∨ AppDist β t t' ∨ AbsDist β t t'

end LabTerm

end SPEta
