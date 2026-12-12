import SPEta.PProjection.ParallelP

/-!
# `ParDup`: parallel duplication with copies at the parent label

`ParDup` is a parallel `DupStep` at block roots, with the copies of a doubling `[t₀,t₁]_α` derived
at the parent label `fin α`. A `DupStep` at a head or a `λ`-body is first pushed to a block root
(`pushed`, `pushed_close`).

`HalfProj` (the conclusion of ½-projectability) carries no count of doublings:

* the `P` side does not move;
* the doubled side takes `ReflTransGen (NormStepAt ℓ)`, then `Sim ℓ`;
* at every real view `ℓ' ≥ ℓ` where the step is real, the doubled side takes a `TransGen` step.

`DoubledRoot` is the case of a doubling at the root, given the induction hypothesis for its
copies. Every step is taken `Cancel`-first (`CancelFirst`): a `Cancel` step, or a step from a
term with no `Cancel` redex.

This file holds the definitions and the structural lemmas of `ParDup`.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace PProjection

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

/-- Parallel `DupStep` at block roots, with the copies of a doubling at the **parent** label. The
`Bool` flag allows a doubling at the root, `ℕ` counts the doublings. -/
inductive ParDup : Lab → Bool → ℕ → LTerm → LTerm → Prop where
  | refl {β : Lab} {b : Bool} (t : LTerm) : ParDup β b 0 t t
  | dbl {α : List Bool} {k₀ k₁ : ℕ} {t t₀ t₁ : LTerm} : (∀ γ a b, t ≠ .pair γ a b) →
      ParDup (.fin α) true k₀ t t₀ → ParDup (.fin α) true k₁ t t₁ →
      ParDup (.fin α) true (k₀ + k₁ + 1) t (.pair α t₀ t₁)
  | abs {β : Lab} {b : Bool} {k : ℕ} {t t' : LTerm} (L : Finset ℕ) :
      (∀ x ∉ L, ParDup β false k (openTerm t (.fvar x)) (openTerm t' (.fvar x))) →
      ParDup β b k (.abs t) (.abs t')
  | app {β : Lab} {b : Bool} {k₁ k₂ : ℕ} {t t' u u' : LTerm} : ParDup β false k₁ t t' →
      ParDup (argLab t' β) true k₂ u u' → ParDup β b (k₁ + k₂) (.app t u) (.app t' u')
  | pair {β : Lab} {b : Bool} {α : List Bool} {k₁ k₂ : ℕ} {a a' c c' : LTerm} :
      ParDup (compLab α false β) true k₁ a a' → ParDup (compLab α true β) true k₂ c c' →
      ParDup β b (k₁ + k₂) (.pair α a c) (.pair α a' c')

/-- `Cancel` steps at a label. -/
abbrev CancelAt (ℓ : Lab) : LTerm → LTerm → Prop := CStep Cancel ℓ

/-- The step is a `Cancel` step, or the source has no `Cancel` redex at `β`. -/
def CancelFirst (β : Lab) (M P : LTerm) : Prop := CancelAt β M P ∨ ∀ Q, ¬ CancelAt β M Q

/-- **The conclusion of ½-projectability** for a step `M → P` at `ℓ` and the doubled side `N`:
`P` has a `ParDup` reduct `O` with `N ↠ N' ~ O`, where `↠` is `ReflTransGen (NormStepAt ℓ)` and
`~` is `Sim ℓ`, and at every view `ℓ' ≥ ℓ` where `M → P` is a step, `N` reaches a term
`Sim ℓ'`-related to `N'` by a `TransGen` chain. -/
def HalfProj (ℓ : Lab) (M P N : LTerm) : Prop :=
  ∃ O N' k', ParDup ℓ true k' P O ∧ ReflTransGen (NormStepAt ℓ) N N' ∧ Sim ℓ N' O ∧
    ∀ ℓ', LabLe ℓ ℓ' → NormStepAt ℓ' M P → ∃ N'', TransGen (NormStepAt ℓ') N N'' ∧ Sim ℓ' N'' N'

/-- **The doubled-root case of ½-projectability**: for a coherent `Wf` non-pair `M` with `ParDup`
reducts `M₀`, `M₁` at `fin α`, a `CancelFirst` step `M → P` gives
`HalfProj (.fin α) M P (.pair α M₀ M₁)`, given ½-projectability for fewer doublings. -/
def DoubledRoot : Prop := ∀ {α : List Bool} {k₀ k₁ : ℕ} {M M₀ M₁ P : LTerm},
  (∀ {ℓ : Lab} {j : ℕ} {M' N' P' : LTerm}, j < k₀ + k₁ + 1 → Coherent M' → Wf ℓ M' →
    ParDup ℓ true j M' N' → CancelFirst ℓ M' P' → NormStepAt ℓ M' P' → HalfProj ℓ M' P' N') →
  Coherent M → Wf (.fin α) M → (∀ γ x y, M ≠ .pair γ x y) →
  ParDup (.fin α) true k₀ M M₀ → ParDup (.fin α) true k₁ M M₁ →
  CancelFirst (.fin α) M P → NormStepAt (.fin α) M P → HalfProj (.fin α) M P (.pair α M₀ M₁)

/-! ## Structural lemmas -/

lemma parDup_zero : ∀ {β : Lab} {b : Bool} {k : ℕ} {M N : LTerm}, ParDup β b k M N →
    k = 0 → M = N := by
  intro β b k M N h
  induction h with
  | refl => intro _; rfl
  | dbl => intro h; omega
  | @abs β b k t t' L _ ih =>
    intro hk
    fresh z ∉ L ∪ LTerm.fv t ∪ LTerm.fv t' with ⟨hz1, hz2, hz3⟩
    have e := congrArg (LabRename.closeRec 0 z) (ih z hz1 hk)
    rw [closeRec_openTerm_fvar hz2, closeRec_openTerm_fvar hz3] at e
    rw [e]
  | app _ _ ih1 ih2 =>
    intro hk
    rw [ih1 (by omega), ih2 (by omega)]
  | pair _ _ ih1 ih2 =>
    intro hk
    rw [ih1 (by omega), ih2 (by omega)]

lemma parDup_rn (z y : ℕ) : ∀ {β : Lab} {b : Bool} {k : ℕ} {a a' : LTerm}, ParDup β b k a a' →
    ParDup β b k (rn z y a) (rn z y a') := by
  intro β b k a a' h
  induction h with
  | refl t => exact .refl _
  | dbl hn _ _ ih0 ih1 => exact .dbl (nonpair_rn hn) ih0 ih1
  | abs L _ ih =>
    refine .abs (L ∪ {z}) (fun x hx => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [← rn_openTerm hx.2, ← rn_openTerm hx.2]
    exact ih x hx.1
  | app _ _ ih1 ih2 => exact .app ih1 (by rw [argLab_rn]; exact ih2)
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2

lemma parDup_lc : ∀ {β : Lab} {b : Bool} {k : ℕ} {a a' : LTerm}, ParDup β b k a a' →
    a.lc → a'.lc := by
  intro β b k a a' h
  induction h with
  | refl => exact id
  | dbl _ _ _ ih0 ih1 => intro ht; exact .pair _ (ih0 ht) (ih1 ht)
  | abs L _ ih =>
    intro ht
    obtain ⟨L₀, hL₀⟩ := lc_abs_inv ht
    refine .abs (L ∪ L₀) _ (fun x hx => ?_)
    simp only [Finset.mem_union, not_or] at hx
    exact ih x hx.1 (hL₀ x hx.2)
  | app _ _ ih1 ih2 => intro ht; obtain ⟨h1, h2⟩ := lc_app_inv ht; exact .app (ih1 h1) (ih2 h2)
  | pair _ _ ih1 ih2 => intro ht; obtain ⟨h1, h2⟩ := lc_pair_inv ht; exact .pair _ (ih1 h1) (ih2 h2)

/-- A `ParDup` step under `λ`, closed at one variable. -/
lemma parDup_close {β : Lab} {b : Bool} {k : ℕ} (z : ℕ) {v w : LTerm} (hv : v.lc) (hw : w.lc)
    (h : ParDup β false k v w) :
    ParDup β b k (.abs (LabRename.closeRec 0 z v)) (.abs (LabRename.closeRec 0 z w)) :=
  .abs ∅
      (fun y _ => by rw [openRec_closeRec z y hv, openRec_closeRec z y hw]; exact parDup_rn z y h)

/-- A plain doubling (no doublings inside the copies). -/
lemma parDup_double {α : List Bool} {t : LTerm} (hn : ∀ γ a b, t ≠ .pair γ a b) :
    ParDup (.fin α) true 1 t (.pair α t t) :=
  ParDup.dbl (k₀ := 0) (k₁ := 0) hn (.refl t) (.refl t)

lemma parDup_flag {β : Lab} {k : ℕ} {M N : LTerm}
    (h : ParDup β false k M N) : ParDup β true k M N := by
  cases h with
  | refl => exact .refl _
  | abs L hb => exact .abs L hb
  | app h1 h2 => exact .app h1 h2
  | pair h1 h2 => exact .pair h1 h2

/-! ## Pushing a `DupStep` to a block root -/

/-- A doubling shorter than its label is undone by `Cancel`. -/
lemma dbl_cancel {β : Lab} (hβ : β ≠ .T) {α : List Bool} {X : LTerm} (hi : ∃ i, Pre (α ++ [i]) β) :
    NormStepAt β (.pair α X X) X := by
  obtain ⟨i, hi⟩ := hi
  refine .root hβ (.inl (.inl ?_))
  have := Cancel.mk (a₀ := X) (a₁ := X) i hi
  cases i <;> simpa using this

/-- The outcome of pushing a `DupStep` step `a → b`: either `b` reaches a doubling `[a,a]_α` of
the whole term by `NormStepAt β` (to be read at the parent label), or `b` reaches by
`NormStepAt β` a `ParDup β false` reduct of `a` with at most one doubling, strictly inside. -/
def Pushed (β : Lab) (a b : LTerm) : Prop :=
  (∃ α, Pre α β ∧ (∀ γ x y, a ≠ .pair γ x y) ∧ ReflTransGen (NormStepAt β) b (.pair α a a)) ∨
    ∃ b' k, k ≤ 1 ∧ ReflTransGen (NormStepAt β) b b' ∧ ParDup β false k a b'

/-- A pushed doubling is closed at a block root: a short one is undone by `Cancel`, a full one is
a `ParDup` doubling. -/
lemma pushed_close {β : Lab} {a b : LTerm} (h : Pushed β a b) :
    ∃ b' k, k ≤ 1 ∧ ReflTransGen (NormStepAt β) b b' ∧ ParDup β true k a b' := by
  rcases h with ⟨α, hpre, hn, hb⟩ | ⟨b', k, hk, hb, hp⟩
  · by_cases hi : ∃ i, Pre (α ++ [i]) β
    · exact ⟨a, 0, by omega, hb.tail (dbl_cancel (ne_T_of_pre hpre) hi), .refl a⟩
    · obtain rfl := pre_label hpre hi
      exact ⟨_, 1, le_rfl, hb, parDup_double hn⟩
  · exact ⟨b', k, hk, hb, parDup_flag hp⟩

/-- **Pushing a `DupStep` to a block root.** A `DupStep` at a head or a `λ`-body is carried up by
`AppDist`/`AbsDist`: it becomes a doubling of a larger subterm, at a block root. -/
theorem pushed : ∀ {β : Lab} {a b : LTerm}, CStep DupStep β a b → Coherent a → Pushed β a b := by
  intro β a b h
  induction h with
  | root _ r =>
    intro _
    cases r with
    | mk hpre hn => exact .inl ⟨_, hpre, hn, .refl⟩
  | @abs L β t t' hs ih =>
    intro ha
    obtain ⟨L', hL'⟩ := ha.abs_inv
    fresh z ∉ L ∪ L' ∪ LTerm.fv t ∪ LTerm.fv t' with ⟨zL, zL', zt, zt'⟩
    have hoA := hL' z zL'
    have hoA' := coherent_dupStep (hs z zL) hoA
    rcases ih z zL hoA with ⟨α, hpre, -, hc⟩ | ⟨c', k, hk, hc', hp⟩
    · left
      refine ⟨α, hpre, (fun γ x y e => by cases e),
          (reflTransGen_normStep_abs_close zt' hoA'.lc hc).trans ?_⟩
      have e : LabRename.closeRec 0 z (.pair α (openTerm t (.fvar z)) (openTerm t (.fvar z))) =
          .pair α t t := by
        simp only [LabRename.closeRec, closeRec_openTerm_fvar zt]
      rw [e]
      exact .single (.root (ne_T_of_pre hpre) (.inl (.inr (.inr .mk))))
    · right
      have hlc := (coherent_of_reflTransGen hc' hoA').lc
      refine ⟨.abs (LabRename.closeRec 0 z c'), k, hk,
        reflTransGen_normStep_abs_close zt' hoA'.lc hc', ?_⟩
      have := parDup_close (b := false) z hoA.lc hlc hp
      rwa [closeRec_openTerm_fvar zt] at this
  | @appL β t t' u hs ih =>
    intro ha
    obtain ⟨ht, _⟩ := Coherent.app_inv ha
    have hβ := CStep.ne_T hs
    rcases ih ht with ⟨α, hpre, -, hc⟩ | ⟨c', k, hk, hc', hp⟩
    · left
      exact ⟨α, hpre, (fun γ x y e => by cases e),
        (reflTransGen_map (fun w => .app w u) (fun _ _ h => .appL h) hc).tail
          (.root hβ (.inl (.inr (.inl .mk))))⟩
    · right
      exact ⟨.app c' u, k, hk, reflTransGen_map (fun w => .app w u) (fun _ _ h => .appL h) hc',
        by simpa using ParDup.app hp (.refl u)⟩
  | @appR β t u u' hs ih =>
    intro ha
    obtain ⟨_, hu⟩ := Coherent.app_inv ha
    obtain ⟨c', k, hk, hc', hp⟩ := pushed_close (ih hu)
    right
    exact ⟨.app t c', k, hk, reflTransGen_map (fun w => .app t w) (fun _ _ h => .appR h) hc',
      by simpa using ParDup.app (.refl t) hp⟩
  | @pairL β α a a' b hs ih =>
    intro ha
    obtain ⟨_, haA, _⟩ := ha.pair_inv
    obtain ⟨c', k, hk, hc', hp⟩ := pushed_close (ih haA)
    right
    exact ⟨.pair α c' b, k, hk, reflTransGen_map (fun w => .pair α w b) (fun _ _ h => .pairL h) hc',
      by simpa using ParDup.pair hp (.refl b)⟩
  | @pairR β α a b b' hs ih =>
    intro ha
    obtain ⟨_, _, hbA⟩ := ha.pair_inv
    obtain ⟨c', k, hk, hc', hp⟩ := pushed_close (ih hbA)
    right
    exact ⟨.pair α a c', k, hk, reflTransGen_map (fun w => .pair α a w) (fun _ _ h => .pairR h) hc',
      by simpa using ParDup.pair (.refl a) hp⟩

/-- Without a doubling at its root, a head keeps its argument's label, at every label. -/
lemma argLab_parDup_any {β : Lab} {k : ℕ} {x y : LTerm} (h : ParDup β false k x y) (β' : Lab) :
    argLab y β' = argLab x β' := by
  cases h with
  | refl => rfl
  | abs => simp [argLab]
  | app h1 _ =>
    cases h1 with
    | refl => exact argLab_app_eq _ _ _ _
    | abs => simp [argLab]
    | app => simp [argLab]
    | pair => simp [argLab]
  | pair => simp [argLab]

lemma argLab_parDup {β : Lab} {k : ℕ} {x y : LTerm} (h : ParDup β false k x y) :
    argLab y β = argLab x β := argLab_parDup_any h β

/-- **A `ParDup` step keeps `Wf`**: every doubling has the full label as index. -/
lemma wf_parDup : ∀ {β : Lab} {b : Bool} {k : ℕ} {M N : LTerm}, ParDup β b k M N →
    Wf β M → Wf β N := by
  intro β b k M N h
  induction h with
  | refl => exact id
  | @dbl α k₀ k₁ t t₀ t₁ _ _ _ ih0 ih1 =>
    intro hw
    exact ⟨.inr (List.prefix_refl α), wf_mono (ih0 hw) (fin_le_comp α false),
      wf_mono (ih1 hw) (fin_le_comp α true)⟩
  | @abs β b k t t' L _ ih =>
    intro hw
    obtain ⟨z, hz⟩ := exists_notMem_finset L
    exact ⟨trivial, (wf_openRec 0 z t' β).1 (ih z hz ((wf_openRec 0 z t β).2 hw.2))⟩
  | app h1 _ ih1 ih2 =>
    intro hw
    exact ⟨trivial, ih1 hw.2.1, ih2 (by rw [argLab_parDup h1]; exact hw.2.2)⟩
  | pair _ _ ih1 ih2 =>
    intro hw
    exact ⟨hw.1, ih1 hw.2.1, ih2 hw.2.2⟩

end PProjection

end SPEta
