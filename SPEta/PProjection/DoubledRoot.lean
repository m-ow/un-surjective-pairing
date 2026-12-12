import SPEta.PProjection.CopyToolbox
import SPEta.PProjection.CanCases

/-!
# The doubled root (`DoubledRoot`)

* `doubledRoot`: the copies of `[M₀,M₁]_α` are derived at `fin α`, so ½-projectability for each
  copy (the induction hypothesis) works at `fin α`, with the same reduct on the source side.
  If the reduct is not a pair, it is doubled again. If it is a pair `[U₀,U₁]_γ`, the step is taken
  `Cancel`-first, so the pair is not a `Cancel` redex (`pair_index`) and `γ = α` by `Wf`; the
  doubled side reaches it by `Cancel` in each copy. The doubled side takes a real step in the
  copy where the step survives (`survival`).

Main result: `doubledRoot`.
-/

namespace SPEta

set_option autoImplicit false

namespace PProjection

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

lemma compLab_fin_append (α w : List Bool) (i : Bool) : compLab α i (.fin w) = .fin (α ++ [i]) := by
  simp [LabTerm.compLab]

lemma prefix_eq_or_snoc_prefix {γ α : List Bool} (h : γ <+: α) : γ = α ∨ ∃ j, γ ++ [j] <+: α := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => left; simp
  | cons j t => right; exact ⟨j, ⟨t, by simp⟩⟩

lemma nonpair_cancel {ℓ : Lab} {t Q : LTerm} (h : CancelAt ℓ t Q) (hn : ∀ γ a b, t ≠ .pair γ a b) :
    ∀ γ a b, Q ≠ .pair γ a b := by
  cases h with
  | root _ r => cases r; exact absurd rfl (hn _ _ _)
  | abs => intro _ _ _ e; cases e
  | appL => intro _ _ _ e; cases e
  | appR => intro _ _ _ e; cases e
  | pairL => exact absurd rfl (hn _ _ _)
  | pairR => exact absurd rfl (hn _ _ _)

lemma parDup_pair_inv {ℓ : Lab} {b : Bool} {k : ℕ} {γ : List Bool} {a c O : LTerm}
    (h : ParDup ℓ b k (.pair γ a c) O) :
    ∃ a' c' k₁ k₂, O = .pair γ a' c' ∧ ParDup (compLab γ false ℓ) true k₁ a a' ∧
      ParDup (compLab γ true ℓ) true k₂ c c' := by
  cases h with
  | refl => exact ⟨a, c, 0, 0, rfl, .refl a, .refl c⟩
  | dbl hn => exact absurd rfl (hn _ _ _)
  | pair h1 h2 => exact ⟨_, _, _, _, rfl, h1, h2⟩

/-! ## The doubled root -/

/-- A copy's doubled side, seen at the copy's real label `α ++ [i]`: a real step there when the
step of the source survives there. -/
lemma copy_chain {α : List Bool} {M P Mi N' : LTerm} (i : Bool) (cMi : Coherent Mi)
    (cN' : Coherent N') (n : ReflTransGen (NormStepAt (.fin α)) Mi N')
    (cl : ∀ ℓ', LabLe (.fin α) ℓ' → NormStepAt ℓ' M P →
      ∃ N'', TransGen (NormStepAt ℓ') Mi N'' ∧ Sim ℓ' N'' N') :
    ∃ Z, ReflTransGen (NormStepAt (.fin (α ++ [i]))) Mi Z ∧ Sim (.fin (α ++ [i])) Z N' ∧
      (NormStepAt (.fin (α ++ [i])) M P → TransGen (NormStepAt (.fin (α ++ [i]))) Mi Z) := by
  by_cases hst : NormStepAt (.fin (α ++ [i])) M P
  · obtain ⟨N'', tg, s⟩ := cl _ (labLe_snoc α i) hst
    obtain ⟨X, tg', s'⟩ := transGen_extend tg s cN' .refl (labLe_snoc α i)
    exact ⟨X, tg'.to_reflTransGen, s', fun _ => tg'⟩
  · obtain ⟨Z, r, s⟩ := RProjection.reflTransGen_normStep_mono n cMi (labLe_snoc α i)
    exact ⟨Z, r, s, fun h => absurd h hst⟩

/-- Closing `[M₀,M₁]_α` from its two components at their real labels. -/
lemma halfProj_of_comps {α : List Bool} {k : ℕ} {M P M₀ M₁ W₀ W₁ O₀ O₁ : LTerm}
    (cM : Coherent M) (hs : NormStepAt (.fin α) M P) (cN : Coherent (.pair α M₀ M₁))
    (cO : Coherent (.pair α O₀ O₁)) (p : ParDup (.fin α) true k P (.pair α O₀ O₁))
    (n0 : ReflTransGen (NormStepAt (.fin (α ++ [false]))) M₀ W₀)
    (t0 : NormStepAt (.fin (α ++ [false])) M P → TransGen (NormStepAt (.fin (α ++ [false]))) M₀ W₀)
    (s0 : Sim (.fin (α ++ [false])) W₀ O₀)
    (n1 : ReflTransGen (NormStepAt (.fin (α ++ [true]))) M₁ W₁)
    (t1 : NormStepAt (.fin (α ++ [true])) M P → TransGen (NormStepAt (.fin (α ++ [true]))) M₁ W₁)
    (s1 : Sim (.fin (α ++ [true])) W₁ O₁) :
    HalfProj (.fin α) M P (.pair α M₀ M₁) := by
  have nn : ReflTransGen (NormStepAt (.fin α)) (.pair α M₀ M₁) (.pair α W₀ W₁) :=
    reflTransGen_pairBoth (by rw [compLab_fin_append]; exact n0)
        (by rw [compLab_fin_append]; exact n1)
  have cW := coherent_of_reflTransGen nn cN
  obtain ⟨_, cW₀, cW₁⟩ := cW.pair_inv
  refine ⟨_, _, k, p, nn, .inr (simP_pair (by simp) cW cO ?_ ?_), ?_⟩
  · rw [compLab_fin_append]; exact Sim.toSimP s0 cW₀
  · rw [compLab_fin_append]; exact Sim.toSimP s1 cW₁
  · intro ℓ' _ hst
    have hT : ℓ' ≠ .T := CStep.ne_T hst
    have e : ∀ i, compLab α i ℓ' = .fin (α ++ [i]) := fun i => by
      simp [LabTerm.compLab, hT]
    refine ⟨_, ?_, .inl rfl⟩
    obtain ⟨j, hj⟩ := survival hs cM.lc
    cases j
    · exact (transGen_map (fun w => .pair α w M₁) (fun _ _ h => .pairL (by rw [e]; exact h))
        (t0 hj)).trans_left
        (reflTransGen_map (fun w => .pair α W₀ w) (fun _ _ h => .pairR (by rw [e]; exact h)) n1)
    · exact Relation.TransGen.trans_right
        (reflTransGen_map (fun w => .pair α w M₁) (fun _ _ h => .pairL (by rw [e]; exact h)) n0)
        (transGen_map (fun w => .pair α W₀ w) (fun _ _ h => .pairR (by rw [e]; exact h)) (t1 hj))

/-- **The doubled-root case of ½-projectability** (`DoubledRoot`): a `CancelFirst` step from a
doubled non-pair is ½-projectable, given ½-projectability for fewer doublings. -/
theorem doubledRoot : DoubledRoot := by
  intro α k₀ k₁ M M₀ M₁ P hI cM wM hn h0 h1 hf hs
  have cP : Coherent P := coherent_of_normStep hs cM
  have cM₀ := (coherent_parDup h0 cM).1
  have cM₁ := (coherent_parDup h1 cM).1
  have cN : Coherent (.pair α M₀ M₁) := (coherent_parDup (ParDup.dbl hn h0 h1) cM).1
  obtain ⟨O₀, N₀, _, p0, n0, s0, cl0⟩ := hI (by omega) cM wM h0 hf hs
  obtain ⟨O₁, N₁, _, p1, n1, s1, cl1⟩ := hI (by omega) cM wM h1 hf hs
  obtain ⟨Z₀, z0, sz0, tz0⟩ := copy_chain false cM₀ (coherent_of_reflTransGen n0 cM₀) n0 cl0
  obtain ⟨Z₁, z1, sz1, tz1⟩ := copy_chain true cM₁ (coherent_of_reflTransGen n1 cM₁) n1 cl1
  have f0 : Sim (.fin (α ++ [false])) Z₀ O₀ :=
    (Sim.equivalence _).trans sz0 (Sim.mono s0 (labLe_snoc α false))
  have f1 : Sim (.fin (α ++ [true])) Z₁ O₁ :=
    (Sim.equivalence _).trans sz1 (Sim.mono s1 (labLe_snoc α true))
  by_cases hnp : ∀ γ a b, P ≠ .pair γ a b
  · have pq := ParDup.dbl hnp p0 p1
    exact halfProj_of_comps cM hs cN (coherent_parDup pq cP).1 pq z0 tz0 f0 z1 tz1 f1
  simp only [not_forall, not_not] at hnp
  obtain ⟨γ, U₀, U₁, rfl⟩ := hnp
  have hγ : γ <+: α := by
    rcases (RProjection.wf_normStep hs wM).1 with h | h
    · cases h
    · exact h
  have hγα : γ = α := by
    rcases prefix_eq_or_snoc_prefix hγ with h | ⟨j, hj⟩
    · exact h
    rcases hf with h | h
    · exact absurd rfl (nonpair_cancel h hn _ _ _)
    · exact absurd hj (pair_index hs hn h rfl j)
  subst γ
  obtain ⟨A₀₀, A₀₁, _, _, rfl, q00, -⟩ := parDup_pair_inv p0
  obtain ⟨A₁₀, A₁₁, _, _, rfl, -, q11⟩ := parDup_pair_inv p1
  obtain ⟨V₀₀, V₀₁, rfl, v0, -⟩ := sim_pairE (by simp) f0
  obtain ⟨V₁₀, V₁₁, rfl, -, v1⟩ := sim_pairE (by simp) f1
  have pq : ParDup (.fin α) true _ (.pair α U₀ U₁) (.pair α A₀₀ A₁₁) := ParDup.pair q00 q11
  have st0 : NormStepAt (.fin (α ++ [false])) (.pair α V₀₀ V₀₁) V₀₀ :=
    normStep_cancel_left (by simp) (List.prefix_refl _)
  have st1 : NormStepAt (.fin (α ++ [true])) (.pair α V₁₀ V₁₁) V₁₁ :=
    normStep_cancel_right (by simp) (List.prefix_refl _)
  rw [compLab_fin_append] at v0 v1
  exact halfProj_of_comps cM hs cN (coherent_parDup pq cP).1 pq (z0.tail st0)
      (fun h => (tz0 h).tail st0)
    v0 (z1.tail st1) (fun h => (tz1 h).tail st1) v1

end PProjection

end SPEta
