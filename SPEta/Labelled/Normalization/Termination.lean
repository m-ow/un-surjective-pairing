import SPEta.Labelled.System
import Mathlib.Tactic.Linarith

/-!
# `NormStepAt` terminates

`NormRule` is `Cancel ∪ AppDist ∪ AbsDist ∪ EtaN`, and `NormStepAt β` applies it at any position not
under `T`. `~` is `Sim β` (`SimP β`), and `[A,B]_γ` is `LTerm.pair γ A B`.

The weight `normWeight β t ∈ ℕ_{≥2}` depends on the label context:

| occurrence            | `normWeight β t`                  |
|-----------------------|-----------------------------------|
| under `T`             | `2`                               |
| variable, constant    | `2`                               |
| `λx.A`                | `2·normWeight(A)`                 |
| `P R`                 | `normWeight(P)·normWeight(R)`     |
| `[A,B]_γ`             | `normWeight(A)+normWeight(B)+1`   |

## Main results

* `two_le_normWeight`, `normWeight_antitone`: `normWeight ≥ 2`, and raising the label context never
  raises `normWeight`;
* `normWeight_eq_of_sim`: `normWeight` is invariant under `~`;
* `normWeight_lt_of_normRule`: every `NormRule` step lowers `normWeight` at its redex;
* `normWeight_lt_of_normStep`: every `NormStepAt` step lowers `normWeight`, at any position. The
  head case uses `argLab_le_cStep` (a step in head position never lowers the argument's label);
* `normStep_wellFounded`: `NormStepAt β` is well-founded;
* `exists_normalFormAt`, `normalFormAt_start`: every term has a `NormalFormAt` normal form, so
  `LabSys.start` never takes its fallback branch.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace LabSys

open LabTerm LTerm LabSys

/-- The weight that every `NormStepAt β` step lowers (see the module doc). -/
def normWeight : Lab → LTerm → ℕ
  | β, .abs t => if β = .T then 2 else 2 * normWeight β t
  | β, .app t u => if β = .T then 2 else normWeight β t * normWeight (argLab t β) u
  | β, .pair α a b =>
    if β = .T then 2 else normWeight (compLab α false β) a + normWeight (compLab α true β) b + 1
  | _, _ => 2

lemma normWeight_T (t : LTerm) : normWeight .T t = 2 := by
  cases t <;> simp [normWeight]

lemma two_le_normWeight : ∀ (t : LTerm) (β : Lab), 2 ≤ normWeight β t
  | .bvar _, _ => le_refl _
  | .fvar _, _ => le_refl _
  | .D, _ | .F, _ | .S, _ => le_refl _
  | .abs t, β => by
    have := two_le_normWeight t β
    unfold normWeight; split_ifs <;> omega
  | .app t u, β => by
    have h1 := two_le_normWeight t β
    have h2 := two_le_normWeight u (argLab t β)
    unfold normWeight; split_ifs
    · exact le_refl _
    · nlinarith
  | .pair α a b, β => by
    have := two_le_normWeight a (compLab α false β)
    unfold normWeight; split_ifs <;> omega

lemma normWeight_pos (t : LTerm) (β : Lab) : 0 < normWeight β t := by
  have := two_le_normWeight t β; omega

/-- Raising the label context never raises `normWeight`. -/
lemma normWeight_antitone : ∀ (t : LTerm) {ℓ ℓ' : Lab}, LabLe ℓ ℓ' →
    normWeight ℓ' t ≤ normWeight ℓ t := by
  intro t
  induction t with
  | abs t ih =>
    intro ℓ ℓ' h
    by_cases hT' : ℓ' = .T
    · subst hT'; rw [normWeight_T]; exact two_le_normWeight _ _
    have hT := h.ne_T hT'
    simp only [normWeight, hT, hT', ite_false]
    have := ih h; omega
  | app t u iht ihu =>
    intro ℓ ℓ' h
    by_cases hT' : ℓ' = .T
    · subst hT'; rw [normWeight_T]; exact two_le_normWeight _ _
    have hT := h.ne_T hT'
    simp only [normWeight, hT, hT', ite_false]
    exact Nat.mul_le_mul (iht h) (ihu (h.argLab t))
  | pair α a b iha ihb =>
    intro ℓ ℓ' h
    by_cases hT' : ℓ' = .T
    · subst hT'; rw [normWeight_T]; exact two_le_normWeight _ _
    have hT := h.ne_T hT'
    simp only [normWeight, hT, hT', ite_false]
    have := iha (h.compLab α false)
    have := ihb (h.compLab α true)
    omega
  | _ =>
    intro ℓ ℓ' _
    simp [normWeight]

lemma normWeight_openRec (k x : ℕ) : ∀ (t : LTerm) (β : Lab),
    normWeight β (LTerm.openRec k (.fvar x) t) = normWeight β t
  | .bvar i, β => by unfold LTerm.openRec; split_ifs <;> rfl
  | .fvar _, _ => rfl
  | .D, _ | .F, _ | .S, _ => rfl
  | .abs t, β => by
    simp only [LTerm.openRec, normWeight, normWeight_openRec (k + 1) x t β]
  | .app t u, β => by
    simp only [LTerm.openRec, normWeight, argLab_openRec, normWeight_openRec k x t β,
      normWeight_openRec k x u (argLab t β)]
  | .pair α a b, β => by
    simp only [LTerm.openRec, normWeight, normWeight_openRec k x a, normWeight_openRec k x b]

lemma normWeight_openTerm (t : LTerm) (x : ℕ) (β : Lab) :
    normWeight β (openTerm t (.fvar x)) = normWeight β t :=
  normWeight_openRec 0 x t β

/-! ## `normWeight` is invariant under `~` -/

lemma normWeight_eq_of_simP {β : Lab} {t t' : LTerm} (h : SimP β t t') :
    normWeight β t = normWeight β t' := by
  induction h with
  | tpos => rw [normWeight_T, normWeight_T]
  | fvar => rfl
  | D | F | S => rfl
  | abs L t t' hb _ ih =>
    obtain ⟨x, hx⟩ := exists_notMem_finset L
    have := ih x hx
    rw [normWeight_openTerm, normWeight_openTerm] at this
    simp only [normWeight, hb, ite_false, this]
  | app hb h₁ _ ih1 ih2 =>
    simp only [normWeight, hb, ite_false, ih1, ih2]
    rw [h₁.argLab_eq hb]
  | pair hb _ _ _ _ ih1 ih2 => simp only [normWeight, hb, ite_false, ih1, ih2]

lemma normWeight_eq_of_sim {β : Lab} {t t' : LTerm}
    (h : Sim β t t') : normWeight β t = normWeight β t' := by
  rcases h with rfl | h
  · rfl
  · exact normWeight_eq_of_simP h

/-! ## Every `NormRule` step lowers `normWeight` at its redex -/

lemma _root_.SPEta.LabTerm.compLab_ne_T_of_ne_T {β : Lab} (hβ : β ≠ .T) (α : List Bool) (i : Bool) :
    compLab α i β ≠ .T := by
  simp [compLab, hβ]

/-- A licensed `Cancel` puts the component at a label no lower than the one it had. -/
lemma _root_.SPEta.LabTerm.compLab_le_of_pre {β : Lab} {α : List Bool} {i : Bool} (hβ : β ≠ .T)
    (h : Pre (α ++ [i]) β) : LabLe (compLab α i β) β := by
  refine .inr ⟨compLab_ne_T_of_ne_T hβ α i, fun δ hδ => ?_⟩
  simp only [compLab, hβ, ite_false, Pre] at hδ
  exact pre_of_prefix hδ h

lemma _root_.SPEta.LabTerm.argLab_pair_of_ne_T (α : List Bool) (a b : LTerm) {β : Lab}
    (hβ : β ≠ .T) :
    argLab (.pair α a b) β = .nil := by
  simp [argLab, hβ]

lemma normWeight_lt_of_normRule {β : Lab} (hβ : β ≠ .T) {t t' : LTerm} (h : NormRule β t t') :
    normWeight β t' < normWeight β t := by
  rcases h with (h | h | h) | h
  · -- `Cancel`
    cases h with
    | @mk α a₀ a₁ i hp =>
      have hle := normWeight_antitone (if i then a₁ else a₀) (compLab_le_of_pre hβ hp)
      have h0 := two_le_normWeight a₀ (compLab α false β)
      have h1 := two_le_normWeight a₁ (compLab α true β)
      simp only [normWeight, hβ, ite_false]
      cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hle ⊢ <;> omega
  · -- `AppDist`
    cases h with
    | @mk α a₀ a₁ r =>
      have h0 : normWeight (argLab a₀ (compLab α false β)) r ≤ normWeight .nil r :=
        normWeight_antitone r (LabLe.nil_le _)
      have h1 : normWeight (argLab a₁ (compLab α true β)) r ≤ normWeight .nil r :=
        normWeight_antitone r (LabLe.nil_le _)
      have hr := two_le_normWeight r .nil
      simp only [normWeight, hβ, compLab_ne_T_of_ne_T hβ, ite_false, argLab_pair_of_ne_T α a₀ a₁ hβ]
      set A := normWeight (compLab α false β) a₀
      set B := normWeight (compLab α true β) a₁
      nlinarith [Nat.mul_le_mul_left A h0, Nat.mul_le_mul_left B h1]
  · -- `AbsDist`
    cases h with
    | @mk α a b =>
      simp only [normWeight, hβ, compLab_ne_T_of_ne_T hβ, ite_false]
      omega
  · -- `EtaN`
    cases h with
    | mk L hn hx =>
      rename_i m₁ m₂
      obtain ⟨x, hxL⟩ := exists_notMem_finset L
      obtain ⟨_, hs, _⟩ := hx x hxL
      have he : normWeight β t' = normWeight β m₁
          := by rw [← normWeight_eq_of_sim hs, normWeight_openTerm]
      have h1 := two_le_normWeight m₁ β
      have h2 := two_le_normWeight m₂ (argLab m₁ β)
      simp only [normWeight, hβ, ite_false]
      rw [he]
      nlinarith

/-! ## Every `NormStepAt` step lowers `normWeight` -/

lemma headSafe_normRule : HeadSafe NormRule := by
  rintro β t t' ((h | h | h) | h) <;> cases h <;> simp [FixedHead]

/-- No step under `T`. -/
lemma _root_.SPEta.LabTerm.CStep.ne_T {r : Lab → LTerm → LTerm → Prop} {β : Lab} {t t' : LTerm}
    (h : CStep r β t t') : β ≠ .T := by
  induction h with
  | root hβ _ => exact hβ
  | abs L t t' _ ih =>
    obtain ⟨x, hx⟩ := exists_notMem_finset L
    exact ih x hx
  | appL _ ih => exact ih
  | appR _ ih => intro hT; subst hT; exact ih (argLab_T _)
  | pairL _ ih => intro hT; subst hT; exact ih (by simp [compLab])
  | pairR _ ih => intro hT; subst hT; exact ih (by simp [compLab])

theorem normWeight_lt_of_normStep {β : Lab} {t t' : LTerm}
    (h : NormStepAt β t t') : normWeight β t' < normWeight
    β t := by
  have hβ := CStep.ne_T h
  induction h with
  | root hβ h => exact normWeight_lt_of_normRule hβ h
  | abs L t t' hs ih =>
    obtain ⟨x, hx⟩ := exists_notMem_finset L
    have := ih x hx (CStep.ne_T (hs x hx))
    rw [normWeight_openTerm, normWeight_openTerm] at this
    simp only [normWeight, hβ, ite_false]
    omega
  | @appL β t t' u h₀ ih =>
    have h1 := ih hβ
    have h2 := normWeight_antitone u (argLab_le_cStep headSafe_normRule h₀)
    have hu := normWeight_pos u (argLab t' β)
    simp only [normWeight, hβ, ite_false]
    calc normWeight β t' * normWeight (argLab t' β) u
          < normWeight β t * normWeight (argLab t' β) u := Nat.mul_lt_mul_of_pos_right h1 hu
      _ ≤ normWeight β t * normWeight (argLab t β) u := Nat.mul_le_mul_left _ h2
  | @appR β t u u' h₀ ih =>
    have h1 := ih (CStep.ne_T h₀)
    simp only [normWeight, hβ, ite_false]
    exact Nat.mul_lt_mul_of_pos_left h1 (normWeight_pos t β)
  | pairL h₀ ih =>
    have := ih (CStep.ne_T h₀)
    simp only [normWeight, hβ, ite_false]
    omega
  | pairR h₀ ih =>
    have := ih (CStep.ne_T h₀)
    simp only [normWeight, hβ, ite_false]
    omega

/-! ## Termination -/

/-- **`NormStepAt β` terminates**, at every root label `β`. -/
theorem normStep_wellFounded (β : Lab) : WellFounded (fun t' t => NormStepAt β t t') :=
  Subrelation.wf (fun h => normWeight_lt_of_normStep h) (InvImage.wf (normWeight β) wellFounded_lt)

/-- Every term has a `NormalFormAt β` normal form. -/
theorem exists_normalFormAt (β : Lab) (t : LTerm) : ∃ b, NormalFormAt β t b := by
  induction t using (normStep_wellFounded β).induction with
  | _ t ih =>
    by_cases h : ∃ t', NormStepAt β t t'
    · obtain ⟨t', ht'⟩ := h
      obtain ⟨b, hb, hn⟩ := ih t' ht'
      exact ⟨b, .head ht' hb, hn⟩
    · exact ⟨t, .refl, h⟩

/-- `start M` is a `NormalFormAt .nil` normal form of `embed M`: the fallback branch never fires. -/
theorem normalFormAt_start (M : PreTerm) : NormalFormAt .nil (embed M) (start M) := by
  have h := exists_normalFormAt .nil (embed M)
  unfold start
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

end LabSys

end SPEta
