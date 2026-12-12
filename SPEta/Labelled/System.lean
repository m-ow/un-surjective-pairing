import SPEta.Labelled.Terms
import SPEta.Approx.LRSystem

/-!
# The labelled system: `Sim`, the rules `EtaN`, `LRule`, `RRule`, and the step relations

Completes the definitions of `SPEta.Labelled.Terms` (namespace `LabTerm`).

Notation: `~` is `Sim β` (with `SimP β` its parallel form), and `M ∼ N` is `Sim .nil M N` (scoped);
`ψ` is `erase`; `≈′` is `LRSystem.ApproxS`.

* `Coherent`: every pair has components with convertible `ψ`;
* `SimP`, `Sim`: `~`, replacing maximal transient (`T`) occurrences by convertible terms;
* `XTree`, `EtaN`: `η` on `~`-classes, with an `x`-tree in argument position;
* `LRule`, `RRule`, `ProjL`: the rules `l`, `r`, and the projections `π_i`;
* `NormRule` (`PairRule` and `EtaN`) with `NormStepAt`, `NormalAt`, `NormalFormAt`, and `RedRule`
  (`Beta`, `ProjL`, `LRule`, `RRule`);
* `embed`, `start`: λβηSP terms as pair-free labelled terms, and a chosen normal form.

## Main results

* `erase_sim`: `ψ` maps `~` into `≈′`, at any defined root label;
* `erase_rStep`: a `RedRule` step at any position is at most one `LRSystem.RedLR` step on `ψ` (none
  when it happens inside a second component);
* `start_reach`: `start M` is reached from `embed M` by `NormStepAt .nil` steps.
-/

namespace SPEta

open PreTerm (openTerm fv)

set_option autoImplicit false

namespace LabSys

open LabTerm LTerm

/-- Free variables of a labelled term. -/
def LTerm.fv : LTerm → Finset ℕ
  | .fvar x => {x}
  | .abs t => LTerm.fv t
  | .app t u => LTerm.fv t ∪ LTerm.fv u
  | .pair _ a b => LTerm.fv a ∪ LTerm.fv b
  | _ => ∅

lemma nil_ne_T : (Lab.nil : Lab) ≠ .T := by simp

/-! ## `~` -/

/-- Every pair coherent (`ψ` of its components convertible), at every position, `T` included, and
locally closed. -/
inductive Coherent : LTerm → Prop where
  | fvar (x : ℕ) : Coherent (.fvar x)
  | D : Coherent .D
  | F : Coherent .F
  | S : Coherent .S
  | abs (L : Finset ℕ) (t : LTerm) : (∀ x ∉ L, Coherent (openTerm t (.fvar x))) → Coherent (.abs t)
  | app {t u : LTerm} : Coherent t → Coherent u → Coherent (.app t u)
  | pair {α : List Bool} {a b : LTerm} : Conv (erase a) (erase b) → Coherent a → Coherent b →
      Coherent (.pair α a b)

lemma Coherent.lc {t : LTerm} (h : Coherent t) : t.lc := by
  induction h with
  | fvar x => exact .fvar x
  | D => exact .D
  | F => exact .F
  | S => exact .S
  | abs L t _ ih => exact .abs L t ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | pair _ _ _ ih1 ih2 => exact .pair _ ih1 ih2

/-- `~` in context `β`, as a parallel relation: the two terms have the same shape at every defined
position, and at every maximal transient (`T`) position they hold locally closed terms with
convertible `ψ`, all pairs coherent (`Coherent`). (Only locally closed terms are related.) -/
inductive SimP : Lab → LTerm → LTerm → Prop where
  | tpos {t t' : LTerm} : Coherent t → Coherent t' → Conv (erase t) (erase t') → SimP .T t t'
  | fvar {β : Lab} (x : ℕ) : β ≠ .T → SimP β (.fvar x) (.fvar x)
  | D {β : Lab} : β ≠ .T → SimP β .D .D
  | F {β : Lab} : β ≠ .T → SimP β .F .F
  | S {β : Lab} : β ≠ .T → SimP β .S .S
  | abs (L : Finset ℕ) {β : Lab} (t t' : LTerm) : β ≠ .T →
      (∀ x ∉ L, SimP β (openTerm t (.fvar x)) (openTerm t' (.fvar x))) →
      SimP β (.abs t) (.abs t')
  | app {β : Lab} {t t' u u' : LTerm} : β ≠ .T → SimP β t t' → SimP (argLab t β) u u' →
      SimP β (.app t u) (.app t' u')
  | pair {β : Lab} {α : List Bool} {a a' b b' : LTerm} : β ≠ .T → Conv (erase a) (erase b) →
      Conv (erase a') (erase b') → SimP (compLab α false β) a a' → SimP (compLab α true β) b b' →
      SimP β (.pair α a b) (.pair α a' b')

/-- `~` in context `β`: equal, or related by `SimP`. -/
def Sim (β : Lab) (a b : LTerm) : Prop := a = b ∨ SimP β a b

lemma SimP.lc {β : Lab} {t t' : LTerm} (h : SimP β t t') : t.lc ∧ t'.lc := by
  induction h with
  | tpos h1 h2 _ => exact ⟨h1.lc, h2.lc⟩
  | fvar x _ => exact ⟨.fvar x, .fvar x⟩
  | D => exact ⟨.D, .D⟩
  | F => exact ⟨.F, .F⟩
  | S => exact ⟨.S, .S⟩
  | abs L t t' _ _ ih =>
    exact ⟨.abs L t (fun x hx => (ih x hx).1), .abs L t' (fun x hx => (ih x hx).2)⟩
  | app _ _ _ ih1 ih2 => exact ⟨.app ih1.1 ih2.1, .app ih1.2 ih2.2⟩
  | pair _ _ _ _ _ ih1 ih2 => exact ⟨.pair _ ih1.1 ih2.1, .pair _ ih1.2 ih2.2⟩

/-- `~` only relates coherent terms. -/
lemma SimP.coherent {β : Lab} {t t' : LTerm} (h : SimP β t t') : Coherent t ∧ Coherent t' := by
  induction h with
  | tpos h1 h2 _ => exact ⟨h1, h2⟩
  | fvar x _ => exact ⟨.fvar x, .fvar x⟩
  | D => exact ⟨.D, .D⟩
  | F => exact ⟨.F, .F⟩
  | S => exact ⟨.S, .S⟩
  | abs L t t' _ _ ih =>
    exact ⟨.abs L t (fun x hx => (ih x hx).1), .abs L t' (fun x hx => (ih x hx).2)⟩
  | app _ _ _ ih1 ih2 => exact ⟨.app ih1.1 ih2.1, .app ih1.2 ih2.2⟩
  | pair _ c1 c2 _ _ ih1 ih2 => exact ⟨.pair c1 ih1.1 ih2.1, .pair c2 ih1.2 ih2.2⟩

lemma SimP.refl {t : LTerm} (ht : Coherent t) : ∀ β : Lab, SimP β t t := by
  induction ht with
  | fvar x => intro β; by_cases hβ : β = .T
              · subst hβ; exact .tpos (.fvar x) (.fvar x) (.refl _)
              · exact .fvar x hβ
  | D => intro β; by_cases hβ : β = .T
         · subst hβ; exact .tpos .D .D (.refl _)
         · exact .D hβ
  | F => intro β; by_cases hβ : β = .T
         · subst hβ; exact .tpos .F .F (.refl _)
         · exact .F hβ
  | S => intro β; by_cases hβ : β = .T
         · subst hβ; exact .tpos .S .S (.refl _)
         · exact .S hβ
  | abs L t hb ih =>
    intro β; by_cases hβ : β = .T
    · subst hβ; exact .tpos (.abs L t hb) (.abs L t hb) (.refl _)
    · exact .abs L t t hβ (fun x hx => ih x hx β)
  | app h1 h2 ih1 ih2 =>
    intro β; by_cases hβ : β = .T
    · subst hβ; exact .tpos (.app h1 h2) (.app h1 h2) (.refl _)
    · exact .app hβ (ih1 β) (ih2 _)
  | pair hc h1 h2 ih1 ih2 =>
    intro β; by_cases hβ : β = .T
    · subst hβ; exact .tpos (.pair hc h1 h2) (.pair hc h1 h2) (.refl _)
    · exact .pair hβ hc hc (ih1 _) (ih2 _)

lemma SimP.T_invA {t t' : LTerm} (h : SimP .T t t') : Coherent t ∧ Coherent t' := by
  cases h with
  | tpos a b _ => exact ⟨a, b⟩
  | fvar _ h => exact absurd rfl h
  | D h | F h | S h => exact absurd rfl h
  | abs _ _ _ h _ => exact absurd rfl h
  | app h _ _ => exact absurd rfl h
  | pair h _ _ _ _ => exact absurd rfl h

lemma SimP.T_inv {t t' : LTerm} (h : SimP .T t t') : t.lc ∧ t'.lc ∧ Conv (erase t) (erase t') := by
  cases h with
  | tpos a b c => exact ⟨a.lc, b.lc, c⟩
  | fvar _ h => exact absurd rfl h
  | D h | F h | S h => exact absurd rfl h
  | abs _ _ _ h _ => exact absurd rfl h
  | app h _ _ => exact absurd rfl h
  | pair h _ _ _ _ => exact absurd rfl h

lemma SimP.D_left {β : Lab} {t : LTerm} (h : SimP β .D t) (hβ : β ≠ .T) : t = .D := by
  cases h with
  | tpos => exact absurd rfl hβ
  | D => rfl

lemma SimP.D_right {β : Lab} {t : LTerm} (h : SimP β t .D) (hβ : β ≠ .T) : t = .D := by
  cases h with
  | tpos => exact absurd rfl hβ
  | D => rfl

/-- `~` at a defined label keeps the head shape, hence the labels of arguments. -/
lemma SimP.argLab_eq {β : Lab} {t t' : LTerm} (h : SimP β t t') (hβ : β ≠ .T) (ℓ : Lab) :
    argLab t ℓ = argLab t' ℓ := by
  cases h with
  | tpos => exact absurd rfl hβ
  | @app _ t₀ t₀' u u' _ h₀ _ =>
    by_cases hD : t₀ = .D
    · subst hD; rw [h₀.D_left hβ]; exact argLab_app_eq _ _ _ _
    · have hD' : t₀' ≠ .D := fun e => hD (by subst e; exact h₀.D_right hβ)
      have n1 : ¬ FixedHead (.app t₀ u) := by cases t₀ <;> simp_all [FixedHead]
      have n2 : ¬ FixedHead (.app t₀' u') := by cases t₀' <;> simp_all [FixedHead]
      rw [argLab_of_not_fixed n1, argLab_of_not_fixed n2]
  | _ => rfl

lemma SimP.symm {β : Lab} {t t' : LTerm} (h : SimP β t t') : SimP β t' t := by
  induction h with
  | tpos h1 h2 h3 => exact .tpos h2 h1 h3.symm
  | fvar x hβ => exact .fvar x hβ
  | D hβ => exact .D hβ
  | F hβ => exact .F hβ
  | S hβ => exact .S hβ
  | abs L t t' hβ _ ih => exact .abs L t' t hβ ih
  | app hβ h₁ _ ih1 ih2 => exact .app hβ ih1 (by rw [← h₁.argLab_eq hβ]; exact ih2)
  | pair hβ c1 c2 _ _ ih1 ih2 => exact .pair hβ c2 c1 ih1 ih2

lemma SimP.trans {β : Lab} {s t u : LTerm} (h1 : SimP β s t) (h2 : SimP β t u) : SimP β s u := by
  induction h1 generalizing u with
  | tpos a1 _ a3 =>
    obtain ⟨_, b2, b3⟩ := h2.T_inv
    exact .tpos a1 h2.T_invA.2 (a3.trans b3)
  | fvar x hβ => exact h2
  | D hβ | F hβ | S hβ => exact h2
  | abs L t t' hβ _ ih =>
    cases h2 with
    | tpos => exact absurd rfl hβ
    | abs L' _ u' _ h2' =>
      refine .abs (L ∪ L') t u' hβ (fun x hx => ?_)
      simp only [Finset.mem_union, not_or] at hx
      exact ih x hx.1 (h2' x hx.2)
  | app hβ h₁ _ ih1 ih2 =>
    cases h2 with
    | tpos => exact absurd rfl hβ
    | app _ k1 k2 => exact .app hβ (ih1 k1) (ih2 (by rw [h₁.argLab_eq hβ]; exact k2))
  | pair hβ c1 _ _ _ ih1 ih2 =>
    cases h2 with
    | tpos => exact absurd rfl hβ
    | pair _ _ c2 k1 k2 => exact .pair hβ c1 c2 (ih1 k1) (ih2 k2)

lemma Sim.equivalence (β : Lab) : Equivalence (Sim β) where
  refl _ := .inl rfl
  symm := by
    rintro a b (rfl | h)
    · exact .inl rfl
    · exact .inr h.symm
  trans := by
    rintro a b c (rfl | h1) (rfl | h2)
    · exact .inl rfl
    · exact .inr h2
    · exact .inr h1
    · exact .inr (h1.trans h2)

/-! ## The rules `EtaN`, `LRule`, `RRule`, `ProjL` -/

/-- The argument `M₂` of `λx.(M₁ M₂)` in `EtaN`: `x`, a transient occurrence convertible to `x`, or
a pair of such trees. -/
inductive XTree (x : ℕ) : Lab → LTerm → Prop where
  | var {ℓ : Lab} : XTree x ℓ (.fvar x)
  | tconv {ℓ : Lab} {s : LTerm} : ℓ = .T → s.lc → Conv (erase s) (.fvar x) → XTree x ℓ s
  | pair {ℓ : Lab} {α : List Bool} {a b : LTerm} : XTree x (compLab α false ℓ) a →
      XTree x (compLab α true ℓ) b → XTree x ℓ (.pair α a b)

/-- Labelled `η` on `~`-classes: `λx.(M₁ M₂) → N` if `M₂` is an `x`-tree and `M₁ ~ N` with `N` free
of `x` (so every `x` of `M₁` sits in a transient occurrence). -/
inductive EtaN : Lab → LTerm → LTerm → Prop where
  | mk (L : Finset ℕ) {β : Lab} {m₁ m₂ n : LTerm} : n.lc →
      (∀ x ∉ L, x ∉ LTerm.fv n ∧ Sim β (openTerm m₁ (.fvar x)) n ∧
        XTree x (argLab (openTerm m₁ (.fvar x)) β) (openTerm m₂ (.fvar x))) →
      EtaN β (.abs (.app m₁ m₂)) n

/-- `l`: `π(π₀X)Y → X` if `β` starts with `0` and `ψ(π₁X)` is convertible to `ψY`. -/
inductive LRule : Lab → LTerm → LTerm → Prop where
  | mk {β : Lab} {x y : LTerm} : β.head = some false → x.lc → y.lc →
      Conv (erase (.app .S x)) (erase y) → LRule β (.app (.app .D (.app .F x)) y) x

/-- `r`: `πY(π₁X) → X` if `β` starts with `1` and `ψ(π₀X)` is convertible to `ψY`. -/
inductive RRule : Lab → LTerm → LTerm → Prop where
  | mk {β : Lab} {x y : LTerm} : β.head = some true → x.lc → y.lc →
      Conv (erase (.app .F x)) (erase y) → RRule β (.app (.app .D y) (.app .S x)) x

/-- `π_i` with local closure (as in `Red`). -/
inductive ProjL : Lab → LTerm → LTerm → Prop where
  | fst {β : Lab} {t u : LTerm} : t.lc → u.lc → ProjL β (.app .F (.app (.app .D t) u)) t
  | snd {β : Lab} {t u : LTerm} : t.lc → u.lc → ProjL β (.app .S (.app (.app .D t) u)) u

/-- The rules `Beta`, `ProjL`, `LRule`, `RRule` (labelled `η` is in `NormRule`). -/
def RedRule (β : Lab) (t t' : LTerm) : Prop :=
  Beta β t t' ∨ ProjL β t t' ∨ LRule β t t' ∨ RRule β t t'

/-- The normalization rules: `PairRule` (`Cancel`, `AppDist`, `AbsDist`) and `EtaN`. -/
def NormRule (β : Lab) (t t' : LTerm) : Prop := PairRule β t t' ∨ EtaN β t t'

/-! ## The system -/

/-- A `NormRule` step at any position, in a term with root label `β`. -/
def NormStepAt (β : Lab) : LTerm → LTerm → Prop := CStep NormRule β

/-- `t` has no `NormStepAt β` step. -/
def NormalAt (β : Lab) (t : LTerm) : Prop := ¬ ∃ t', NormStepAt β t t'

/-- `b` is a `NormalAt β` reduct of `a` by `NormStepAt β`. -/
def NormalFormAt (β : Lab) (a b : LTerm) : Prop :=
  Relation.ReflTransGen (NormStepAt β) a b ∧ NormalAt β b

/-- `M ∼ N`: `~` at the root label `.nil`. Scoped to `LabSys`. -/
scoped infix:50 " ∼ " => LabSys.Sim LabTerm.Lab.nil

/-- λβηSP terms as pair-free labelled terms. -/
def embed : PreTerm → LTerm
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .abs t => .abs (embed t)
  | .app t u => .app (embed t) (embed u)
  | .D => .D
  | .F => .F
  | .S => .S

lemma erase_embed : ∀ M : PreTerm, erase (embed M) = M
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .abs t => by simp [embed, erase, erase_embed t]
  | .app t u => by simp [embed, erase, erase_embed t, erase_embed u]
  | .D | .F | .S => rfl

open Classical in
/-- A chosen `NormalFormAt .nil` of `embed M` (`embed M` itself if there is none). -/
noncomputable def start (M : PreTerm) : LTerm :=
  if h : ∃ b, NormalFormAt .nil (embed M) b then h.choose else embed M

/-! ## `ψ` maps `~` into `≈′` -/

/-- A transient argument position sits under `π` or `πP`: a head in the scope of `≈′`. -/
lemma inScope_of_argLab_T {f : LTerm} {β : Lab} (hβ : β ≠ .T) (h : argLab f β = .T) :
    LRSystem.InScope (erase f) := by
  unfold argLab at h
  split at h
  · exact absurd (by cases β <;> simp_all [Lab.cons]) hβ
  · exact absurd (by cases β <;> simp_all [Lab.cons]) hβ
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩
  · simp [hβ] at h

lemma erase_simP {β : Lab} {t t' : LTerm} (h : SimP β t t') (hβ : β ≠ .T) :
    LRSystem.ApproxS (erase t) (erase t') := by
  induction h with
  | tpos => exact absurd rfl hβ
  | fvar => exact .refl _
  | D | F | S => exact .refl _
  | abs L t t' hb _ ih =>
    refine .abs L (erase t) (erase t') (fun x hx => ?_)
    have := ih x hx hb
    rwa [erase_openTerm, erase_openTerm] at this
  | @app β t t' u u' hb h₁ hs ih1 ih2 =>
    by_cases hT : argLab t β = .T
    · rw [hT] at hs
      obtain ⟨h1, h2, h3⟩ := hs.T_inv
      exact .appC (ih1 hb) (inScope_of_argLab_T hb hT) (erase_lc h1) (erase_lc h2) h3
    · exact .app (ih1 hb) (ih2 hT)
  | @pair β α a a' b b' hb _ _ _ _ ih1 _ =>
    exact ih1 (by simp [compLab, hb])

/-- `ψ` maps `~` into `≈′`, at any defined root label. -/
theorem erase_sim {β : Lab} (hβ : β ≠ .T) {t t' : LTerm} (h : Sim β t t') :
    LRSystem.ApproxS (erase t) (erase t') := by
  rcases h with rfl | h
  · exact .refl _
  · exact erase_simP h hβ

/-- `~`-related terms have convertible `ψ`. -/
lemma SimP.conv {β : Lab} {t t' : LTerm} (h : SimP β t t') : Conv (erase t) (erase t') := by
  by_cases hβ : β = .T
  · subst hβ
    exact h.T_inv.2.2
  · exact (erase_simP h hβ).conv (erase_lc h.lc.1)

/-- Raising the label context keeps `~` (a transient position stays transient, and a position that
becomes transient holds convertible terms). -/
lemma SimP.mono {ℓ ℓ' : Lab} {t t' : LTerm} (h : SimP ℓ t t') (hle : LabLe ℓ ℓ') :
    SimP ℓ' t t' := by
  by_cases hT' : ℓ' = .T
  · subst hT'; exact .tpos h.coherent.1 h.coherent.2 h.conv
  induction h generalizing ℓ' with
  | tpos => exact absurd (hle.resolve_right (by simp)) hT'
  | fvar x _ => exact .fvar x hT'
  | D => exact .D hT'
  | F => exact .F hT'
  | S => exact .S hT'
  | abs L t t' _ _ ih => exact .abs L t t' hT' (fun x hx => ih x hx hle hT')
  | @app β t t' u u' _ _ k2 ih1 ih2 =>
    refine .app hT' (ih1 hle hT') ?_
    by_cases hT2 : argLab t ℓ' = .T
    · rw [hT2]; exact .tpos k2.coherent.1 k2.coherent.2 k2.conv
    · exact ih2 (hle.argLab t) hT2
  | pair _ c1 c2 _ _ ih1 ih2 =>
    exact .pair hT' c1 c2 (ih1 (hle.compLab _ _) (by simp [compLab, hT']))
      (ih2 (hle.compLab _ _) (by simp [compLab, hT']))

/-! ## `RedRule` steps under `ψ` -/

lemma lc_abs_inv {t : LTerm} (h : (LTerm.abs t).lc) :
    ∃ L : Finset ℕ, ∀ x ∉ L, (openTerm t (.fvar x)).lc := by
  cases h with
  | abs L _ h => exact ⟨L, h⟩

lemma lc_app_inv {t u : LTerm} (h : (LTerm.app t u).lc) : t.lc ∧ u.lc := by
  cases h with
  | app h1 h2 => exact ⟨h1, h2⟩

lemma lc_pair_inv {α : List Bool} {a b : LTerm} (h : (LTerm.pair α a b).lc) : a.lc ∧ b.lc := by
  cases h with
  | pair _ h1 h2 => exact ⟨h1, h2⟩

lemma reflGen_cases {r : PreTerm → PreTerm → Prop} {a b : PreTerm} (h : Relation.ReflGen r a b) :
    a = b ∨ r a b := by
  cases h with
  | refl => exact .inl rfl
  | single h => exact .inr h

/-- A `RedRule` step at the root is one `LRSystem.RedLR` step on `ψ`. -/
lemma erase_rroot {β : Lab} {t t' : LTerm} (h : RedRule β t t') (ht : t.lc) :
    LRSystem.RedLR (erase t) (erase t') := by
  rcases h with h | h | h | h
  · cases h with
    | mk h1 h2 =>
      simp only [erase]
      rw [erase_openTerm]
      exact .beta (erase_lc h1) (erase_lc h2)
  · cases h with
    | fst h1 h2 => exact .fst (erase_lc h1) (erase_lc h2)
    | snd h1 h2 => exact .snd (erase_lc h1) (erase_lc h2)
  · cases h with
    | mk _ h1 h2 h3 => exact .spl (erase_lc h1) (erase_lc h2) h3
  · cases h with
    | mk _ h1 h2 h3 => exact .spr (erase_lc h1) (erase_lc h2) h3

/-- A `RedRule` step at any position is zero or one `LRSystem.RedLR` steps on `ψ` (zero inside a
second component). -/
theorem erase_rStep {β : Lab} {t t' : LTerm} (h : CStep RedRule β t t') (ht : t.lc) :
    Relation.ReflGen LRSystem.RedLR (erase t) (erase t') := by
  induction h with
  | root _ h => exact .single (erase_rroot h ht)
  | abs L t t' _ ih =>
    obtain ⟨L₀, hL₀⟩ := lc_abs_inv ht
    by_cases he : ∃ x, x ∉ L ∪ L₀ ∪ fv (erase t) ∪ fv (erase t') ∧
        erase (openTerm t (.fvar x)) = erase (openTerm t' (.fvar x))
    · obtain ⟨x, hx, he⟩ := he
      simp only [Finset.mem_union, not_or] at hx
      rw [erase_openTerm, erase_openTerm] at he
      have := openTerm_fvar_inj hx.1.2 hx.2 he
      simp only [erase, this]
      exact .refl
    · push Not at he
      refine .single (.abs (L ∪ L₀ ∪ fv (erase t) ∪ fv (erase t')) (erase t) (erase t')
          (fun x hx => ?_))
      have hx' := hx
      simp only [Finset.mem_union, not_or] at hx'
      rcases reflGen_cases (ih x hx'.1.1.1 (hL₀ x hx'.1.1.2)) with h | h
      · exact absurd h (he x hx)
      · rwa [erase_openTerm, erase_openTerm] at h
  | appL _ ih =>
    obtain ⟨h1, h2⟩ := lc_app_inv ht
    rcases reflGen_cases (ih h1) with h | h
    · simp only [erase, h]; exact .refl
    · exact .single (.appL h (erase_lc h2))
  | appR _ ih =>
    obtain ⟨h1, h2⟩ := lc_app_inv ht
    rcases reflGen_cases (ih h2) with h | h
    · simp only [erase, h]; exact .refl
    · exact .single (.appR (erase_lc h1) h)
  | pairL _ ih => exact ih (lc_pair_inv ht).1
  | pairR _ _ => exact .refl

/-! ## `start M` is reached by `NormStepAt` steps -/

lemma start_reach (M : PreTerm) :
    Relation.ReflTransGen (NormStepAt .nil) (embed M) (start M) := by
  unfold start
  split
  · next h => exact h.choose_spec.1
  · exact .refl

end LabSys

end SPEta
