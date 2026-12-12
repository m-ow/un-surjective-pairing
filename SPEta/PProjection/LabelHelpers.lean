import SPEta.PProjection.ParallelP

/-!
# Label, `Sim` and chain helpers

Small helpers used across `PProjection`: `pre_of_le`, `compLab_le`, `sim_pairE`,
`reflTransGen_pairBoth`, `transGen_abs_close`, `transGen_map`.
-/

namespace SPEta

open PreTerm (openTerm)

namespace PProjection

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

/-! ## Labels -/

lemma pre_of_le {α : List Bool} {ℓ ℓ' : Lab} (h : LabLe ℓ ℓ') (hT : ℓ' ≠ .T)
    (hp : Pre α ℓ) : Pre α ℓ' := by
  rcases h with h | ⟨-, h⟩
  · exact absurd h hT
  · exact h α hp

lemma compLab_le {α : List Bool} {i : Bool} {ℓ ℓ' : Lab} (h : LabLe ℓ ℓ') (hT : ℓ' ≠ .T) :
    LabLe (compLab α i ℓ) (compLab α i ℓ') := by
  have := LabLe.ne_T h hT
  simp only [compLab, this, hT, ite_false]; exact LabLe.refl _

/-! ## Pairs -/

/-- A term `Sim`-related to a pair (at a defined label) is a pair with the same index. -/
lemma sim_pairE {ℓ : Lab} (hℓ : ℓ ≠ .T) {α : List Bool} {u U₀ U₁ : LTerm}
    (h : Sim ℓ u (.pair α U₀ U₁)) :
    ∃ V₀ V₁, u = .pair α V₀ V₁ ∧ Sim (compLab α false ℓ) V₀ U₀ ∧
      Sim (compLab α true ℓ) V₁ U₁ := by
  rcases h with rfl | h
  · exact ⟨U₀, U₁, rfl, .inl rfl, .inl rfl⟩
  · cases h with
    | tpos => exact absurd rfl hℓ
    | pair _ _ _ h0 h1 => exact ⟨_, _, rfl, .inr h0, .inr h1⟩

lemma reflTransGen_pairBoth {ℓ : Lab} {α : List Bool} {a a' c c' : LTerm}
    (ha : ReflTransGen (NormStepAt (compLab α false ℓ)) a a')
    (hc : ReflTransGen (NormStepAt (compLab α true ℓ)) c c') :
    ReflTransGen (NormStepAt ℓ) (.pair α a c) (.pair α a' c') :=
  (reflTransGen_map (fun w => .pair α w c) (fun _ _ h => .pairL h) ha).trans
    (reflTransGen_map (fun w => .pair α a' w) (fun _ _ h => .pairR h) hc)

/-! ## `TransGen` chains in contexts -/

lemma transGen_abs_close {β : Lab} {z : ℕ} {s O : LTerm} (hz : z ∉ LTerm.fv s)
    (hs : (openTerm s (.fvar z)).lc) (h : TransGen (NormStepAt β) (openTerm s (.fvar z)) O) :
    TransGen (NormStepAt β) (.abs s) (.abs (LabRename.closeRec 0 z O)) := by
  obtain ⟨c, h1, h2⟩ := TransGen.head'_iff.mp h
  have l1 := normStep_lc h1 hs
  exact TransGen.head' (cStep_abs_close (fun z y _ _ _ h => normRule_rn z y h) hz l1 h1)
    (reflTransGen_normStep_abs_close_of_lc l1 h2)

lemma transGen_map {β β' : Lab} {a b : LTerm} (f : LTerm → LTerm)
    (hf : ∀ x y, NormStepAt β x y → NormStepAt β' (f x) (f y)) (h : TransGen (NormStepAt β) a b) :
    TransGen (NormStepAt β') (f a) (f b) := by
  induction h with
  | single h => exact .single (hf _ _ h)
  | tail _ h ih => exact ih.tail (hf _ _ h)

end PProjection

end SPEta
