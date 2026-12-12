import SPEta.RProjection.WfInvariant

/-!
# `SplitDev`: developments with split rules

`SplitDev sp m β a c`: `a` develops to `c` at label `β` by a derivation of kind `m : Tag`. `Tag.tm`
is `ParSplit`: the constructors of `LabSys.Par` without `fst`/`snd`/`lrule`/`rrule`, plus `dev`.
`Tag.f`, `.s`, `.l`, `.r` are the developments of a projection redex, with base rules (`fbase`, …)
and split rules (`fsplit`, …) that develop a pair in the argument componentwise. The split rules
require `sp = true`; `LabSys.Par` is `SplitDev false .tm` (`of_par`, `to_par`).

In this file `can` is `Cancel`.

## Main results

* `SplitDev.cc`: both sides are `Coherent`, with convertible erasures;
* `of_par`, `to_par`: `LabSys.Par` embeds in `ParSplit`, and `SplitDev false` maps back to
  `LabSys.Par`;
* `SplitDev.mono_of_ne_T`, `SplitDev.mono`: label monotonicity;
* `SplitDev.argLab_le`: `ParSplit` never lowers the argument's label;
* `SplitDev.wf`: `SplitDev` keeps `Wf`;
* `SplitDev.rn`, `parSplit_abs_close`: renaming, and closing under `λ`.
-/

namespace SPEta

open PreTerm (openTerm closeRec)

set_option autoImplicit false

namespace RProjectionPlus

open LabTerm LTerm LabSys LabRename Relation

/-- The kind of a `SplitDev` derivation: the main relation, or one of the four developments of a
projection redex. -/
inductive Tag where
  | tm | f | s | l | r
  deriving DecidableEq

/-- Developments with split rules, by kind `Tag` (see the module docstring). -/
inductive SplitDev (sp : Bool) : Tag → Lab → LTerm → LTerm → Prop where
  | tpos {t t' : LTerm} : Coherent t → Coherent t' → Conv (erase t) (erase t') →
      SplitDev sp .tm .T t t'
  | fvar {β : Lab} (x : ℕ) : β ≠ .T → SplitDev sp .tm β (.fvar x) (.fvar x)
  | D {β : Lab} : β ≠ .T → SplitDev sp .tm β .D .D
  | F {β : Lab} : β ≠ .T → SplitDev sp .tm β .F .F
  | S {β : Lab} : β ≠ .T → SplitDev sp .tm β .S .S
  | abs (L : Finset ℕ) {β : Lab} (t t' : LTerm) : β ≠ .T →
      (∀ x ∉ L, SplitDev sp .tm β (openTerm t (.fvar x)) (openTerm t' (.fvar x))) →
      SplitDev sp .tm β (.abs t) (.abs t')
  | app {β : Lab} {t t' u u' : LTerm} : β ≠ .T → SplitDev sp .tm β t t' →
      SplitDev sp .tm (argLab t β) u u' → SplitDev sp .tm β (.app t u) (.app t' u')
  | pair {β : Lab} {α : List Bool} {a a' b b' : LTerm} : β ≠ .T → Conv (erase a) (erase b) →
      Conv (erase a') (erase b') → SplitDev sp .tm (compLab α false β) a a' →
      SplitDev sp .tm (compLab α true β) b b' → SplitDev sp .tm β (.pair α a b) (.pair α a' b')
  | beta (L : Finset ℕ) {β : Lab} {t t' u u' : LTerm} : β ≠ .T →
      (∀ x ∉ L, SplitDev sp .tm β (openTerm t (.fvar x)) (openTerm t' (.fvar x))) →
      SplitDev sp .tm .nil u u' → SplitDev sp .tm β (.app (.abs t) u) (openTerm t' u')
  | dev {m : Tag} {β : Lab} {a c : LTerm} : m ≠ .tm → SplitDev sp m β a c → SplitDev sp .tm β a c
  | fbase {β : Lab} {t t' u : LTerm} : β ≠ .T → SplitDev sp .tm β t t' → Coherent u →
      SplitDev sp .f β (.app .F (.app (.app .D t) u)) t'
  | fsplit {β : Lab} {γ : List Bool} {P₀ P₁ R₀ R₁ : LTerm} : sp = true →
      β ≠ .T → Conv (erase P₀) (erase P₁) → SplitDev sp .f (.fin (γ ++ [false])) (.app .F P₀) R₀ →
      SplitDev sp .f (.fin (γ ++ [true])) (.app .F P₁) R₁ →
      SplitDev sp .f β (.app .F (.pair (false :: γ) P₀ P₁)) (.pair γ R₀ R₁)
  | sbase {β : Lab} {t u u' : LTerm} : β ≠ .T → Coherent t → SplitDev sp .tm β u u' →
      SplitDev sp .s β (.app .S (.app (.app .D t) u)) u'
  | ssplit {β : Lab} {γ : List Bool} {P₀ P₁ R₀ R₁ : LTerm} : sp = true →
      β ≠ .T → Conv (erase P₀) (erase P₁) → SplitDev sp .s (.fin (γ ++ [false])) (.app .S P₀) R₀ →
      SplitDev sp .s (.fin (γ ++ [true])) (.app .S P₁) R₁ →
      SplitDev sp .s β (.app .S (.pair (true :: γ) P₀ P₁)) (.pair γ R₀ R₁)
  | lbase {β : Lab} {x x' y : LTerm} : β ≠ .T → β.head = some false → Coherent y →
      Conv (erase (.app .S x)) (erase y) → SplitDev sp .tm β x x' →
      SplitDev sp .l β (.app (.app .D (.app .F x)) y) x'
  | lsplit {β : Lab} {γ : List Bool} {y P₀ P₁ R₀ R₁ : LTerm} : sp = true →
      β ≠ .T → β.head = some false → Conv (erase P₀) (erase P₁) →
      SplitDev sp .l (.fin (false :: γ ++ [false])) (.app (.app .D P₀) y) R₀ →
      SplitDev sp .l (.fin (false :: γ ++ [true])) (.app (.app .D P₁) y) R₁ →
      SplitDev sp .l β (.app (.app .D (.pair γ P₀ P₁)) y) (.pair (false :: γ) R₀ R₁)
  | rbase {β : Lab} {x x' y : LTerm} : β ≠ .T → β.head = some true → Coherent y →
      Conv (erase (.app .F x)) (erase y) → SplitDev sp .tm β x x' →
      SplitDev sp .r β (.app (.app .D y) (.app .S x)) x'
  | rsplit {β : Lab} {γ : List Bool} {y P₀ P₁ R₀ R₁ : LTerm} : sp = true →
      β ≠ .T → β.head = some true → Conv (erase P₀) (erase P₁) →
      SplitDev sp .r (.fin (true :: γ ++ [false])) (.app (.app .D y) P₀) R₀ →
      SplitDev sp .r (.fin (true :: γ ++ [true])) (.app (.app .D y) P₁) R₁ →
      SplitDev sp .r β (.app (.app .D y) (.pair γ P₀ P₁)) (.pair (true :: γ) R₀ R₁)

/-- **`ParSplit`**: `LabSys.Par` with the four split rules, the `Tag.tm` part of `SplitDev`. -/
abbrev ParSplit (sp : Bool) (β : Lab) (a c : LTerm) : Prop := SplitDev sp .tm β a c

variable {sp : Bool}

/-! ## Coherence and `erase` -/

lemma conv_app {t t' u u' : LTerm} (ht : Coherent t) (hu' : Coherent u')
    (h1 : Conv (erase t) (erase t'))
    (h2 : Conv (erase u) (erase u')) : Conv (erase (.app t u)) (erase (.app t' u')) :=
  Conv.app_cong (erase_lc ht.lc) (erase_lc hu'.lc) h1 h2

/-- Both sides of a `SplitDev` derivation are `Coherent`, with convertible erasures. -/
theorem SplitDev.cc {m : Tag} {β : Lab} {a c : LTerm} (h : SplitDev sp m β a c) :
    Coherent a ∧ Coherent c ∧ Conv (erase a) (erase c) := by
  induction h with
  | tpos h1 h2 h3 => exact ⟨h1, h2, h3⟩
  | fvar x _ => exact ⟨.fvar x, .fvar x, .refl _⟩
  | D => exact ⟨.D, .D, .refl _⟩
  | F => exact ⟨.F, .F, .refl _⟩
  | S => exact ⟨.S, .S, .refl _⟩
  | abs L t t' _ _ ih =>
    exact ⟨.abs L t (fun x hx => (ih x hx).1), .abs L t' (fun x hx => (ih x hx).2.1),
      LabSys.conv_abs (fun x hx => (ih x hx).2.2)⟩
  | app _ _ _ ih1 ih2 =>
    exact ⟨.app ih1.1 ih2.1, .app ih1.2.1 ih2.2.1, conv_app ih1.1 ih2.2.1 ih1.2.2 ih2.2.2⟩
  | pair _ c1 c2 _ _ ih1 ih2 =>
    exact ⟨.pair c1 ih1.1 ih2.1, .pair c2 ih1.2.1 ih2.2.1, ih1.2.2⟩
  | @beta L β t t' u u' _ _ _ ih ihu =>
    have habs : Coherent (.abs t') := .abs L t' (fun x hx => (ih x hx).2.1)
    have habs0 : Coherent (.abs t) := .abs L t (fun x hx => (ih x hx).1)
    refine ⟨.app habs0 ihu.1, coherent_openTerm habs ihu.2.1, ?_⟩
    have h1 : Conv (erase (.app (.abs t) u)) (erase (.app (.abs t') u')) :=
      conv_app habs0 ihu.2.1 (LabSys.conv_abs (fun x hx => (ih x hx).2.2)) ihu.2.2
    refine h1.trans ?_
    rw [erase_openTerm]
    exact .red (.beta (erase_lc habs.lc) (erase_lc ihu.2.1.lc))
  | dev _ _ ih => exact ih
  | @fbase β t t' u _ _ hu ih =>
    refine ⟨.app .F (.app (.app .D ih.1) hu), ih.2.1, ?_⟩
    have : LRSystem.RedLR (erase (.app .F (.app (.app .D t) u))) (erase t) :=
      .fst (erase_lc ih.1.lc) (erase_lc hu.lc)
    exact (LRSystem.redLR_conv this).trans ih.2.2
  | fsplit _ _ c _ _ ih0 ih1 | ssplit _ _ c _ _ ih0 ih1 =>
    obtain ⟨a0, r0, e0⟩ := ih0
    obtain ⟨a1, r1, e1⟩ := ih1
    obtain ⟨hf, p0⟩ := Coherent.app_inv a0
    refine ⟨.app hf (.pair c p0 (Coherent.app_inv a1).2), .pair ?_ r0 r1, e0⟩
    exact e0.symm.trans ((conv_app hf (Coherent.app_inv a1).2 (.refl _) c).trans e1)
  | @sbase β t u u' _ ht _ ih =>
    refine ⟨.app .S (.app (.app .D ht) ih.1), ih.2.1, ?_⟩
    have : LRSystem.RedLR (erase (.app .S (.app (.app .D t) u))) (erase u) :=
      .snd (erase_lc ht.lc) (erase_lc ih.1.lc)
    exact (LRSystem.redLR_conv this).trans ih.2.2
  | @lbase β x x' y _ _ hy hc _ ih =>
    refine ⟨.app (.app .D (.app .F ih.1)) hy, ih.2.1, ?_⟩
    have : LRSystem.RedLR (erase (.app (.app .D (.app .F x)) y)) (erase x) :=
      .spl (erase_lc ih.1.lc) (erase_lc hy.lc) hc
    exact (LRSystem.redLR_conv this).trans ih.2.2
  | lsplit sq _ _ c _ _ ih0 ih1 =>
    obtain ⟨a0, r0, e0⟩ := ih0
    obtain ⟨a1, r1, e1⟩ := ih1
    obtain ⟨d0, hy⟩ := Coherent.app_inv a0
    obtain ⟨d1, -⟩ := Coherent.app_inv a1
    refine ⟨.app (.app .D (.pair c (Coherent.app_inv d0).2 (Coherent.app_inv d1).2)) hy,
      .pair ?_ r0 r1, e0⟩
    refine e0.symm.trans ((conv_app (.app .D (Coherent.app_inv d0).2) hy ?_ (.refl _)).trans e1)
    exact conv_app .D (Coherent.app_inv d1).2 (.refl _) c
  | @rbase β x x' y _ _ hy hc _ ih =>
    refine ⟨.app (.app .D hy) (.app .S ih.1), ih.2.1, ?_⟩
    have : LRSystem.RedLR (erase (.app (.app .D y) (.app .S x))) (erase x) :=
      .spr (erase_lc ih.1.lc) (erase_lc hy.lc) hc
    exact (LRSystem.redLR_conv this).trans ih.2.2
  | rsplit sq _ _ c _ _ ih0 ih1 =>
    obtain ⟨a0, r0, e0⟩ := ih0
    obtain ⟨a1, r1, e1⟩ := ih1
    obtain ⟨d0, p0⟩ := Coherent.app_inv a0
    obtain ⟨-, p1⟩ := Coherent.app_inv a1
    refine ⟨.app d0 (.pair c p0 p1), .pair ?_ r0 r1, e0⟩
    exact e0.symm.trans ((conv_app d0 p1 (.refl _) c).trans e1)

theorem SplitDev.coherent {m : Tag} {β : Lab} {a c : LTerm} (h : SplitDev sp m β a c) :
    Coherent a ∧ Coherent c :=
  ⟨h.cc.1, h.cc.2.1⟩

theorem SplitDev.conv {m : Tag} {β : Lab} {a c : LTerm} (h : SplitDev sp m β a c) :
    Conv (erase a) (erase c) :=
  h.cc.2.2

/-! ## `Par ⊆ ParSplit`, and `SplitDev false` is `Par` -/

/-- `LabSys.Par` embeds in `ParSplit`, for any `sp`. -/
theorem of_par {β : Lab} {a c : LTerm} (h : LabSys.Par β a c) : ParSplit sp β a c := by
  induction h with
  | tpos h1 h2 h3 => exact .tpos h1 h2 h3
  | fvar x hβ => exact .fvar x hβ
  | D hβ => exact .D hβ
  | F hβ => exact .F hβ
  | S hβ => exact .S hβ
  | abs L t t' hβ _ ih => exact .abs L t t' hβ ih
  | app hβ _ _ ih1 ih2 => exact .app hβ ih1 ih2
  | pair hβ c1 c2 _ _ ih1 ih2 => exact .pair hβ c1 c2 ih1 ih2
  | beta L hβ _ _ ih ihu => exact .beta L hβ ih ihu
  | fst hβ _ hu ih => exact .dev (by decide) (.fbase hβ ih hu)
  | snd hβ ht _ ih => exact .dev (by decide) (.sbase hβ ht ih)
  | lrule hβ hh hy hc _ ih => exact .dev (by decide) (.lbase hβ hh hy hc ih)
  | rrule hβ hh hy hc _ ih => exact .dev (by decide) (.rbase hβ hh hy hc ih)

/-- **`SplitDev` without splits is `Par`**: a `SplitDev false` derivation (any tag) is a
`LabSys.Par` derivation; the base rules are `Par.fst`, `Par.snd`, `Par.lrule`, `Par.rrule`. -/
theorem to_par {m : Tag} {β : Lab} {a c : LTerm}
    (h : SplitDev false m β a c) : LabSys.Par β a c := by
  induction h with
  | tpos h1 h2 h3 => exact .tpos h1 h2 h3
  | fvar x hβ => exact .fvar x hβ
  | D hβ => exact .D hβ
  | F hβ => exact .F hβ
  | S hβ => exact .S hβ
  | abs L t t' hβ _ ih => exact .abs L t t' hβ ih
  | app hβ _ _ ih1 ih2 => exact .app hβ ih1 ih2
  | pair hβ c1 c2 _ _ ih1 ih2 => exact .pair hβ c1 c2 ih1 ih2
  | beta L hβ _ _ ih ihu => exact .beta L hβ ih ihu
  | dev _ _ ih => exact ih
  | fbase hβ _ hu ih => exact .fst hβ ih hu
  | sbase hβ ht _ ih => exact .snd hβ ht ih
  | lbase hβ hh hy hc _ ih => exact .lrule hβ hh hy hc ih
  | rbase hβ hh hy hc _ ih => exact .rrule hβ hh hy hc ih
  | fsplit sq => exact nomatch sq
  | ssplit sq => exact nomatch sq
  | lsplit sq => exact nomatch sq
  | rsplit sq => exact nomatch sq

/-! ## Exact label monotonicity -/

lemma labLe_T_eq {ℓ' : Lab} (h : LabLe .T ℓ') : ℓ' = .T := h.resolve_right (by simp)

/-- **Exact monotonicity** of every tag, to a label `≠ .T`. -/
theorem SplitDev.mono_of_ne_T {m : Tag} {ℓ ℓ' : Lab} {t t' : LTerm} (h : SplitDev sp m ℓ t t')
    (hle : LabLe ℓ ℓ') (hT' : ℓ' ≠ .T) : SplitDev sp m ℓ' t t' := by
  induction h generalizing ℓ' with
  | tpos => exact absurd (labLe_T_eq hle) hT'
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
  | beta L _ _ ku ih _ => exact .beta L hT' (fun x hx => ih x hx hle hT') ku
  | dev hm _ ih => exact .dev hm (ih hle hT')
  | fbase _ _ hu ih => exact .fbase hT' (ih hle hT') hu
  | fsplit sq _ c h0 h1 _ _ => exact .fsplit sq hT' c h0 h1
  | sbase _ ht _ ih => exact .sbase hT' ht (ih hle hT')
  | ssplit sq _ c h0 h1 _ _ => exact .ssplit sq hT' c h0 h1
  | lbase _ hh hy hc _ ih => exact .lbase hT' (hle.head_tail hT' hh).1 hy hc (ih hle hT')
  | lsplit sq _ hh c h0 h1 _ _ => exact .lsplit sq hT' (hle.head_tail hT' hh).1 c h0 h1
  | rbase _ hh hy hc _ ih => exact .rbase hT' (hle.head_tail hT' hh).1 hy hc (ih hle hT')
  | rsplit sq _ hh c h0 h1 _ _ => exact .rsplit sq hT' (hle.head_tail hT' hh).1 c h0 h1

/-- **Exact monotonicity of `ParSplit`** in the label: at `.T` by `tpos`, elsewhere by
`SplitDev.mono_of_ne_T`. -/
theorem SplitDev.mono {ℓ ℓ' : Lab} {t t' : LTerm} (h : ParSplit sp ℓ t t') (hle : LabLe ℓ ℓ') :
    ParSplit sp ℓ' t t' := by
  by_cases hT' : ℓ' = .T
  · subst hT'; exact .tpos h.coherent.1 h.coherent.2 h.conv
  · exact h.mono_of_ne_T hle hT'

/-! ## Argument labels and `Wf` -/

lemma SplitDev.not_tm_D {m : Tag} {β : Lab} {c : LTerm} (hm : m ≠ .tm)
    (h : SplitDev sp m β .D c) : False := by
  cases h <;> exact hm rfl

lemma SplitDev.not_tm_appD {m : Tag} {β : Lab} {x c : LTerm} (hm : m ≠ .tm)
    (h : SplitDev sp m β (.app .D x) c) : False := by
  cases h <;> exact hm rfl

/-- `ParSplit` never lowers the label of the argument of a term. -/
lemma SplitDev.argLab_le {β : Lab} (hβ : β ≠ .T) {t t₁ : LTerm} (h : ParSplit sp β t t₁) :
    LabLe (argLab t β) (argLab t₁ β) := by
  by_cases hf : FixedHead t
  · cases t with
    | D => cases h with
      | tpos => exact absurd rfl hβ
      | D => exact LabLe.refl _
      | dev hm h' => exact (h'.not_tm_D hm).elim
    | F => cases h with
      | tpos => exact absurd rfl hβ
      | F => exact LabLe.refl _
      | dev hm h' => cases h' <;> exact absurd rfl hm
    | S => cases h with
      | tpos => exact absurd rfl hβ
      | S => exact LabLe.refl _
      | dev hm h' => cases h' <;> exact absurd rfl hm
    | app f x =>
      cases f with
      | D => cases h with
        | tpos => exact absurd rfl hβ
        | app _ h1 _ => cases h1 with
          | tpos => exact absurd rfl hβ
          | D => exact LabLe.refl _
          | dev hm h' => exact (h'.not_tm_D hm).elim
        | dev hm h' => exact (h'.not_tm_appD hm).elim
      | _ => simp [FixedHead] at hf
    | _ => simp [FixedHead] at hf
  · rw [argLab_of_not_fixed hf]; simp only [hβ, ↓reduceIte]; exact LabLe.nil_le _

/-- `Wf` of the target from `Wf` of the source. -/
theorem SplitDev.wf {m : Tag} {β : Lab} {a c : LTerm} (h : SplitDev sp m β a c) :
    Wf β a → Wf β c := by
  induction h with
  | tpos => intro _; exact RProjection.wf_T _
  | fvar => exact id
  | D | F | S => exact id
  | abs L t t' _ _ ih =>
    intro hw
    obtain ⟨x, hx⟩ := exists_notMem_finset L
    exact ⟨trivial, (wf_openRec 0 x t' _).1 (ih x hx ((wf_openRec 0 x t _).2 hw.2))⟩
  | app hβ p1 _ ih1 ih2 =>
    intro hw
    exact ⟨trivial, ih1 hw.2.1, wf_mono (ih2 hw.2.2) (p1.argLab_le hβ)⟩
  | pair _ _ _ _ _ ih1 ih2 => intro hw; exact ⟨hw.1, ih1 hw.2.1, ih2 hw.2.2⟩
  | @beta L β t t' u u' hβ _ _ ih ihu =>
    intro hw
    obtain ⟨x, hx⟩ := exists_notMem_finset L
    have ht : Wf β t' := (wf_openRec 0 x t' _).1 (ih x hx ((wf_openRec 0 x t _).2 hw.2.1.2))
    have hu : Wf .nil u := by
      have e : argLab (.abs t) β = .nil := by simp [argLab, hβ]
      have := hw.2.2; rw [e] at this; exact this
    exact RProjection.wf_openTerm ht (ihu hu)
  | dev _ _ ih => exact ih
  | @fbase β t t' u hβ _ _ ih =>
    intro hw
    have e : argLab .D (argLab .F β) = β := by simp only [argLab]; exact piFst_cons_false hβ
    have := hw.2.2.2.1.2.2; rw [e] at this; exact ih this
  | fsplit _ hβ _ _ _ ih0 ih1 | ssplit _ hβ _ _ _ ih0 ih1 =>
    rintro ⟨-, -, hK0, hK1, hK2⟩
    simp only [argLab] at hK0 hK1 hK2
    rw [compLab_of (Lab.cons_ne_T _ hβ)] at hK1 hK2
    refine ⟨.inr ?_, ?_, ?_⟩
    · rcases hK0 with h | h
      · exact absurd h (Lab.cons_ne_T _ hβ)
      · have := (pre_cons.1 h).2; rwa [Lab.tail_cons] at this
    · rw [compLab_of hβ]; exact ih0 ⟨trivial, trivial, hK1⟩
    · rw [compLab_of hβ]; exact ih1 ⟨trivial, trivial, hK2⟩
  | @sbase β t u u' hβ _ _ ih =>
    intro hw
    have e : argLab (.app .D t) (argLab .S β) = β := by
      simp only [argLab]; exact piSnd_cons_true hβ
    have := hw.2.2.2.2; rw [e] at this; exact ih this
  | @lbase β x x' y hβ hh _ _ _ ih =>
    intro hw
    have e : argLab .F (argLab .D β) = (β.tail).cons false := by
      simp only [argLab]; rw [piFst_head hβ hh]; rfl
    have := hw.2.1.2.2.2.2; rw [e] at this
    exact ih (wf_mono this (LabSys.cons_tail_le hβ hh))
  | lsplit _ hβ hh _ _ _ ih0 ih1 | rsplit _ hβ hh _ _ _ ih0 ih1 =>
    intro hw
    have ht := Lab.tail_ne_T hβ
    simp [Wf, Every, WfAt, argLab, piFst_head hβ hh, piSnd_head hβ hh, compLab_of ht, ht] at hw
    refine ⟨.inr (pre_cons.2 ⟨hh, by tauto⟩), ?_, ?_⟩ <;> rw [compLab_of hβ]
    · apply ih0; simp [Wf, Every, WfAt, argLab, Lab.piFst, Lab.piSnd, Lab.head, Lab.tail]; tauto
    · apply ih1; simp [Wf, Every, WfAt, argLab, Lab.piFst, Lab.piSnd, Lab.head, Lab.tail]; tauto
  | @rbase β x x' y hβ hh _ _ _ ih =>
    intro hw
    have e : argLab .S (argLab (.app .D y) β) = (β.tail).cons true := by
      simp only [argLab]; rw [piSnd_head hβ hh]; rfl
    have := hw.2.2.2.2; rw [e] at this
    exact ih (wf_mono this (LabSys.cons_tail_le hβ hh))

/-! ## Renaming, and closing under `λ` -/

/-- `SplitDev` is closed under renaming. -/
theorem SplitDev.rn (z y : ℕ) {m : Tag} {β : Lab} {t t' : LTerm} (h : SplitDev sp m β t t') :
    SplitDev sp m β (LabRename.rn z y t) (LabRename.rn z y t') := by
  have opn : ∀ {β : Lab} {t t' : LTerm} {L : Finset ℕ},
      (∀ x ∉ L, SplitDev sp .tm β (LabRename.rn z y (openTerm t (.fvar x)))
        (LabRename.rn z y (openTerm t' (.fvar x)))) →
      ∀ x ∉ L ∪ {z}, SplitDev sp .tm β (openTerm (LabRename.rn z y t) (.fvar x))
        (openTerm (LabRename.rn z y t') (.fvar x)) := by
    intro β t t' L k x hx
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [← rn_openTerm hx.2, ← rn_openTerm hx.2]
    exact k x hx.1
  induction h with
  | tpos h1 h2 h3 => exact .tpos (coherent_rn z y h1) (coherent_rn z y h2) (conv_rn z y h3)
  | fvar x hβ =>
    by_cases hx : x = z
    · simp only [LabRename.rn, hx, ite_true]; exact .fvar y hβ
    · simp only [LabRename.rn, hx, ite_false]; exact .fvar x hβ
  | D hβ => exact .D hβ
  | F hβ => exact .F hβ
  | S hβ => exact .S hβ
  | abs L t t' hβ _ ih => exact .abs _ _ _ hβ (opn ih)
  | app hβ _ _ ih1 ih2 => exact .app hβ ih1 (by rw [argLab_rn]; exact ih2)
  | pair hβ c1 c2 _ _ ih1 ih2 => exact .pair hβ (conv_rn z y c1) (conv_rn z y c2) ih1 ih2
  | @beta L β t t' u u' hβ _ _ ih ihu =>
    have e : LabRename.rn z y (openTerm t' u') =
        openTerm (LabRename.rn z y t') (LabRename.rn z y u') := rn_openRec z y u' t' 0
    rw [e]
    exact .beta _ hβ (opn ih) ihu
  | dev hm _ ih => exact .dev hm ih
  | fbase hβ _ hu ih => exact .fbase hβ ih (coherent_rn z y hu)
  | fsplit sq hβ c _ _ ih0 ih1 => exact .fsplit sq hβ (conv_rn z y c) ih0 ih1
  | sbase hβ ht _ ih => exact .sbase hβ (coherent_rn z y ht) ih
  | ssplit sq hβ c _ _ ih0 ih1 => exact .ssplit sq hβ (conv_rn z y c) ih0 ih1
  | lbase hβ hh hy hc _ ih => exact .lbase hβ hh (coherent_rn z y hy) (conv_rn z y hc) ih
  | lsplit sq hβ hh c _ _ ih0 ih1 => exact .lsplit sq hβ hh (conv_rn z y c) ih0 ih1
  | rbase hβ hh hy hc _ ih => exact .rbase hβ hh (coherent_rn z y hy) (conv_rn z y hc) ih
  | rsplit sq hβ hh c _ _ ih0 ih1 => exact .rsplit sq hβ hh (conv_rn z y c) ih0 ih1

/-- `ParSplit` under `λ`, from one fresh variable. -/
lemma parSplit_abs_close {β : Lab} (hβ : β ≠ .T) {z : ℕ} {s w : LTerm} (hz : z ∉ LTerm.fv s)
    (h : ParSplit sp β (openTerm s (.fvar z)) w) :
    ParSplit sp β (.abs s) (.abs (closeRec 0 z w)) := by
  refine .abs ∅ _ _ hβ (fun y _ => ?_)
  rw [openRec_closeRec z y h.coherent.2.lc, ← rn_openTerm_fresh hz]
  exact h.rn z y

end RProjectionPlus

end SPEta
