import SPEta.PProjection.CopyToolbox

/-!
# Survival of a step in a copy

* `survival`: a `NormStepAt (.fin α)` step is still a step at `fin (α ++ [j])` for some `j`. The
  three views `α`, `α0`, `α1` of a position differ only where the word of `α` is used up, and
  there the heads `.D` and `.app .D Y` send exactly one of the two copies to `T` (`CopyView`).
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace PProjection

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

/-! ## Survival -/

/-- The views at a position of the parent `α` and of the copies `α0`, `α1`: still diverging
at the end of the word, or one copy equal to the parent. -/
def CopyView (β β₀ β₁ : Lab) : Prop :=
  (∃ w, β = .fin w ∧ β₀ = .fin (w ++ [false]) ∧ β₁ = .fin (w ++ [true])) ∨ β = β₀ ∨ β = β₁

lemma copyView_compLab {β β₀ β₁ : Lab} (h : CopyView β β₀ β₁) (γ : List Bool) (i : Bool) :
    CopyView (compLab γ i β) (compLab γ i β₀) (compLab γ i β₁) := by
  rcases h with ⟨w, rfl, rfl, rfl⟩ | rfl | rfl
  · exact .inr (.inl (by simp [LabTerm.compLab]))
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

lemma copyView_piFst (w : List Bool) :
    CopyView (Lab.fin w).piFst (Lab.fin (w ++ [false])).piFst (Lab.fin (w ++ [true])).piFst := by
  rcases w with _ | ⟨b, w⟩
  · exact .inr (.inl (by simp [Lab.piFst, Lab.head, Lab.tail]))
  · cases b
    · exact .inl ⟨w, by simp [Lab.piFst, Lab.head, Lab.tail]⟩
    · exact .inr (.inl (by simp [Lab.piFst, Lab.head]))

lemma copyView_piSnd (w : List Bool) :
    CopyView (Lab.fin w).piSnd (Lab.fin (w ++ [false])).piSnd (Lab.fin (w ++ [true])).piSnd := by
  rcases w with _ | ⟨b, w⟩
  · exact .inr (.inr (by simp [Lab.piSnd, Lab.head, Lab.tail]))
  · cases b
    · exact .inr (.inl (by simp [Lab.piSnd, Lab.head]))
    · exact .inl ⟨w, by simp [Lab.piSnd, Lab.head, Lab.tail]⟩

lemma copyView_argLab {β β₀ β₁ : Lab} (h : CopyView β β₀ β₁) (t : LTerm) :
    CopyView (argLab t β) (argLab t β₀) (argLab t β₁) := by
  rcases h with ⟨w, rfl, rfl, rfl⟩ | rfl | rfl
  · unfold LabTerm.argLab
    split
    · exact .inl ⟨false :: w, by simp [Lab.cons]⟩
    · exact .inl ⟨true :: w, by simp [Lab.cons]⟩
    · exact copyView_piFst w
    · exact copyView_piSnd w
    · exact .inr (.inl (by simp))
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem surv_gen {β : Lab} {t t' : LTerm} (h : CStep NormRule β t t') :
    t.lc → ∀ {β₀ β₁ : Lab}, CopyView β β₀ β₁ → NormStepAt β₀ t t' ∨ NormStepAt β₁ t t' := by
  induction h with
  | root hβ r =>
    intro _ β₀ β₁ hi
    rcases hi with ⟨w, rfl, rfl, rfl⟩ | rfl | rfl
    · exact .inl (.root (by simp) (NormRule.mono r (labLe_snoc w false) (by simp)))
    · exact .inl (.root hβ r)
    · exact .inr (.root hβ r)
  | abs L t t' hs ih =>
    intro hl β₀ β₁ hi
    fresh z ∉ L ∪ LTerm.fv t ∪ LTerm.fv t' with ⟨zL, zt, zt'⟩
    have l1 := LTerm.lc_openTerm_fvar hl z
    have l2 : (openTerm t' (.fvar z)).lc := normStep_lc (hs z zL) l1
    rcases ih z zL l1 hi with h' | h'
    · left
      have := normStep_abs_close zt l2 h'
      rwa [closeRec_openTerm_fvar zt'] at this
    · right
      have := normStep_abs_close zt l2 h'
      rwa [closeRec_openTerm_fvar zt'] at this
  | appL _ ih =>
    intro hl _ _ hi
    exact (ih (lc_app_inv hl).1 hi).imp .appL .appL
  | @appR _ t _ _ _ ih =>
    intro hl _ _ hi
    exact (ih (lc_app_inv hl).2 (copyView_argLab hi t)).imp .appR .appR
  | @pairL _ γ _ _ _ _ ih =>
    intro hl _ _ hi
    exact (ih (lc_pair_inv hl).1 (copyView_compLab hi γ false)).imp .pairL .pairL
  | @pairR _ γ _ _ _ _ ih =>
    intro hl _ _ hi
    exact (ih (lc_pair_inv hl).2 (copyView_compLab hi γ true)).imp .pairR .pairR

/-- **Survival**: a step at the parent label is a step at the label of one of the copies. -/
theorem survival {α : List Bool} {M P : LTerm} (h : NormStepAt (.fin α) M P) (hl : M.lc) :
    ∃ j, NormStepAt (.fin (α ++ [j])) M P :=
  (surv_gen h hl (.inl ⟨α, rfl, rfl, rfl⟩)).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)

end PProjection

end SPEta
