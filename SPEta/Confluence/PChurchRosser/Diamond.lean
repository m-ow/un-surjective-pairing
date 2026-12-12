import SPEta.Confluence.PChurchRosser.NJoin

/-!
# The diamond of `ParDup` up to `NormJoin`

`parDupDiamond_of_parDup`: two `PProjection.ParDup` steps (copies at the parent label) from one
`Coherent` term, at any label and flag, are joined by one more `ParDup` step on each side, up to
`NormJoin` (joinability by `NormStepAt` up to `Sim`). Strong induction on `k₁ + k₂`, then
induction on the first derivation, inverting the second.

* `dbl` vs `dbl`/`abs`/`app`: the copies are joined at `fin α` (the inner induction hypothesis
  for the first copies, the outer one when the second derivation is the doubling). The side
  `[X₀,X₁]_α` needs its copies at `fin (αi)`: `parDup_mono`, at the cost of `NormStepAt` steps
  and `Sim`. The other side is closed by `ParDup.dbl`.
* congruences: `NormJoin.abs_close`, `NormJoin.app` (head label kept by `argLab_parDup`),
  `NormJoin.pair`.
* at `T`: no doubling (`parDup_T`).
-/

namespace SPEta

open PreTerm (openTerm closeRec)

set_option autoImplicit false

namespace PChurchRosser

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

/-- Two `ParDup`-reducts joined by one `ParDup` each, up to `NormJoin`. -/
def ParDupDiamond (ℓ : Lab) (b : Bool) (N₁ N₂ : LTerm) : Prop :=
  ∃ E₁ E₂ j₁ j₂, ParDup ℓ b j₁ N₁ E₁ ∧ ParDup ℓ b j₂ N₂ E₂ ∧ NormJoin ℓ E₁ E₂

lemma ParDupDiamond.symm {ℓ : Lab} {b : Bool} {N₁ N₂ : LTerm} (h : ParDupDiamond ℓ b N₁ N₂) :
    ParDupDiamond ℓ b N₂ N₁ := by
  obtain ⟨E₁, E₂, j₁, j₂, p, q, n⟩ := h
  exact ⟨E₂, E₁, j₂, j₁, q, p, n.symm⟩

lemma parDupDiamond_T {ℓ : Lab} {b : Bool} {k₁ k₂ : ℕ} {M N₁ N₂ : LTerm} (hT : ℓ = .T)
    (h₁ : ParDup ℓ b k₁ M N₁) (h₂ : ParDup ℓ b k₂ M N₂) : ParDupDiamond ℓ b N₁ N₂ := by
  obtain ⟨rfl, -⟩ := parDup_T h₁ hT
  obtain ⟨rfl, -⟩ := parDup_T h₂ hT
  exact ⟨_, _, 0, 0, .refl _, .refl _, NormJoin.refl _⟩

/-- A copy joined at `fin α`, raised to its real label `fin (αi)`. -/
lemma raise {α : List Bool} (i : Bool) {j : ℕ} {x E : LTerm} (cx : Coherent x)
    (h : ParDup (.fin α) true j x E) :
    ∃ E'' j', ParDup (compLab α i (.fin α)) true j' x E'' ∧
      NormJoin (compLab α i (.fin α)) E E'' := by
  obtain ⟨u'', u''', k'', -, p, n, s⟩ := parDup_mono h cx (fin_le_comp α i)
  exact ⟨u'', k'', p, ⟨u''', u'', n, .refl, s⟩⟩

/-- The side `[t₀,t₁]_α`: its copies go up to `fin (αi)`. -/
lemma pair_side {α : List Bool} {t₀ t₁ E₀ E₁ : LTerm} {j₀ j₁ : ℕ}
    (cN : Coherent (.pair α t₀ t₁)) (p₀ : ParDup (.fin α) true j₀ t₀ E₀)
    (p₁ : ParDup (.fin α) true j₁ t₁ E₁) :
    ∃ F₀ F₁ j, ParDup (.fin α) true j (.pair α t₀ t₁) (.pair α F₀ F₁) ∧ Coherent (.pair α F₀ F₁) ∧
      NormJoin (compLab α false (.fin α)) E₀ F₀ ∧ NormJoin (compLab α true (.fin α)) E₁ F₁ := by
  obtain ⟨-, c₀, c₁⟩ := cN.pair_inv
  obtain ⟨F₀, i₀, r₀, m₀⟩ := raise false c₀ p₀
  obtain ⟨F₁, i₁, r₁, m₁⟩ := raise true c₁ p₁
  have pp : ParDup (.fin α) true (i₀ + i₁) (.pair α t₀ t₁) (.pair α F₀ F₁) := .pair r₀ r₁
  exact ⟨F₀, F₁, _, pp, (coherent_parDup pp cN).1, m₀, m₁⟩

lemma fin_ne_T (α : List Bool) : (Lab.fin α) ≠ .T := by simp

/-- `dbl` against a non-doubling `ParDup` (to `M'`), given the joins of the copies. -/
lemma dbl_join {α : List Bool} {t₀ t₁ M' : LTerm} (hn' : ∀ γ a c, M' ≠ .pair γ a c)
    (cN : Coherent (.pair α t₀ t₁)) (cM' : Coherent M')
    (J₀ : ParDupDiamond (.fin α) true t₀ M') (J₁ : ParDupDiamond (.fin α) true t₁ M') :
    ParDupDiamond (.fin α) true (.pair α t₀ t₁) M' := by
  obtain ⟨-, c₀, c₁⟩ := cN.pair_inv
  obtain ⟨E₀, E₀', j₀, j₀', p₀, q₀, n₀⟩ := J₀
  obtain ⟨E₁, E₁', j₁, j₁', p₁, q₁, n₁⟩ := J₁
  obtain ⟨F₀, F₁, j, pp, cF, m₀, m₁⟩ := pair_side cN p₀ p₁
  have qq : ParDup (.fin α) true (j₀' + j₁' + 1) M' (.pair α E₀' E₁') := .dbl hn' q₀ q₁
  have cE : Coherent (.pair α E₀' E₁') := (coherent_parDup qq cM').1
  have cE₀ : Coherent E₀ := (coherent_parDup p₀ c₀).1
  have cE₁ : Coherent E₁ := (coherent_parDup p₁ c₁).1
  have cE₀' : Coherent E₀' := (coherent_parDup q₀ cM').1
  have cE₁' : Coherent E₁' := (coherent_parDup q₁ cM').1
  refine ⟨_, _, j, _, pp, qq, NormJoin.pair (fin_ne_T α) cF cE ?_ ?_⟩
  · exact NormJoin.trans cE₀ m₀.symm (n₀.mono cE₀ cE₀' (fin_le_comp α false))
  · exact NormJoin.trans cE₁ m₁.symm (n₁.mono cE₁ cE₁' (fin_le_comp α true))

/-- `dbl` against `dbl`, given the joins of the copies. -/
lemma dbl_dbl {α : List Bool} {t₀ t₁ s₀ s₁ : LTerm}
    (cN : Coherent (.pair α t₀ t₁)) (cN' : Coherent (.pair α s₀ s₁))
    (J₀ : ParDupDiamond (.fin α) true t₀ s₀) (J₁ : ParDupDiamond (.fin α) true t₁ s₁) :
    ParDupDiamond (.fin α) true (.pair α t₀ t₁) (.pair α s₀ s₁) := by
  obtain ⟨-, c₀, c₁⟩ := cN.pair_inv
  obtain ⟨-, d₀, d₁⟩ := cN'.pair_inv
  obtain ⟨E₀, E₀', j₀, j₀', p₀, q₀, n₀⟩ := J₀
  obtain ⟨E₁, E₁', j₁, j₁', p₁, q₁, n₁⟩ := J₁
  obtain ⟨F₀, F₁, j, pp, cF, m₀, m₁⟩ := pair_side cN p₀ p₁
  obtain ⟨G₀, G₁, j', qq, cG, m₀', m₁'⟩ := pair_side cN' q₀ q₁
  have cE₀ : Coherent E₀ := (coherent_parDup p₀ c₀).1
  have cE₁ : Coherent E₁ := (coherent_parDup p₁ c₁).1
  have cE₀' : Coherent E₀' := (coherent_parDup q₀ d₀).1
  have cE₁' : Coherent E₁' := (coherent_parDup q₁ d₁).1
  refine ⟨_, _, j, j', pp, qq, NormJoin.pair (fin_ne_T α) cF cG ?_ ?_⟩
  · exact NormJoin.trans cE₀ m₀.symm
      (NormJoin.trans cE₀' (n₀.mono cE₀ cE₀' (fin_le_comp α false)) m₀')
  · exact NormJoin.trans cE₁ m₁.symm
      (NormJoin.trans cE₁' (n₁.mono cE₁ cE₁' (fin_le_comp α true)) m₁')

/-- `ParDupDiamond` for abstractions, from `ParDupDiamond` for the opened bodies. -/
lemma parDupDiamond_abs {β : Lab} {b : Bool} {k k₂ : ℕ} {t t' t'' : LTerm} {L L₂ : Finset ℕ}
    (hT : β ≠ .T) (L₀ : Finset ℕ) (cM : Coherent (.abs t))
    (hb : ∀ x ∉ L, ParDup β false k (openTerm t (.fvar x)) (openTerm t' (.fvar x)))
    (hb₂ : ∀ x ∉ L₂, ParDup β false k₂ (openTerm t (.fvar x)) (openTerm t'' (.fvar x)))
    (H : ∀ x ∉ L₀, ParDupDiamond β false (openTerm t' (.fvar x)) (openTerm t'' (.fvar x))) :
    ParDupDiamond β b (.abs t') (.abs t'') := by
  obtain ⟨Lc, hLc⟩ := cM.abs_inv
  fresh z ∉ L ∪ L₂ ∪ Lc ∪ L₀ ∪ LTerm.fv t' ∪ LTerm.fv t'' with ⟨z1, z2, z3, z0, z4, z5⟩
  have cz := hLc z z3
  obtain ⟨E₁, E₂, j₁, j₂, p₁, p₂, nj⟩ := H z z0
  have c1 : Coherent (openTerm t' (.fvar z)) := (coherent_parDup (hb z z1) cz).1
  have c2 : Coherent (openTerm t'' (.fvar z)) := (coherent_parDup (hb₂ z z2) cz).1
  have cE₁ : Coherent E₁ := (coherent_parDup p₁ c1).1
  have cE₂ : Coherent E₂ := (coherent_parDup p₂ c2).1
  refine ⟨.abs (closeRec 0 z E₁), .abs (closeRec 0 z E₂), j₁, j₂, ?_, ?_,
    NormJoin.abs_close hT z cE₁ cE₂ nj⟩
  · have := parDup_close (b := b) z c1.lc cE₁.lc p₁
    rwa [closeRec_openTerm_fvar z4] at this
  · have := parDup_close (b := b) z c2.lc cE₂.lc p₂
    rwa [closeRec_openTerm_fvar z5] at this

/-- `ParDupDiamond` for applications, from `ParDupDiamond` for the functions and the
arguments. -/
lemma parDupDiamond_app {β : Lab} {b : Bool} {k₁ k₂ k₁'' : ℕ} {t t' t'' u u' u'' : LTerm}
    (hT : β ≠ .T) (ct : Coherent t) (cu : Coherent u) (ht : ParDup β false k₁ t t')
    (hu : ParDup (argLab t' β) true k₂ u u') (ht2 : ParDup β false k₁'' t t'')
    (Ht : ParDupDiamond β false t' t'')
    (Hu : ParDupDiamond (argLab t' β) true u' u'') :
    ParDupDiamond β b (.app t' u') (.app t'' u'') := by
  obtain ⟨T₁, T₂, a₁, a₂, pt₁, pt₂, njt⟩ := Ht
  have e2 : argLab t'' β = argLab t' β := by rw [argLab_parDup ht2, argLab_parDup ht]
  obtain ⟨U₁, U₂, b₁, b₂, pu₁, pu₂, nju⟩ := Hu
  have cT₁ : Coherent T₁ := (coherent_parDup pt₁ (coherent_parDup ht ct).1).1
  have cU₁ : Coherent U₁ := (coherent_parDup pu₁ (coherent_parDup hu cu).1).1
  have f1 : argLab T₁ β = argLab t' β := argLab_parDup pt₁
  have f2 : argLab T₂ β = argLab t' β := by rw [argLab_parDup pt₂, e2]
  refine ⟨.app T₁ U₁, .app T₂ U₂, _, _, .app pt₁ (by rw [f1]; exact pu₁),
    .app pt₂ (by rw [f2]; exact pu₂), ?_⟩
  exact NormJoin.app hT cT₁ cU₁ njt (by rw [f1]; exact nju) (by rw [f1, f2])

/-- **The diamond of `ParDup`, up to `NormJoin`**, for at most `n` doublings in all. -/
theorem parDupDiamond_of_parDup : ∀ (n : ℕ) {ℓ : Lab} {b : Bool} {k₁ : ℕ} {M N₁ : LTerm},
    ParDup ℓ b k₁ M N₁ →
    ∀ {k₂ : ℕ} {N₂ : LTerm}, ParDup ℓ b k₂ M N₂ → k₁ + k₂ ≤ n → Coherent M →
      ParDupDiamond ℓ b N₁ N₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro ℓ b k₁ M N₁ h₁
  induction h₁ with
  | refl t =>
    intro k₂ N₂ h₂ _ _
    exact ⟨N₂, N₂, k₂, 0, h₂, .refl _, NormJoin.refl _⟩
  | @dbl α k₀ k₁' t t₀ t₁ hn h0 h1 ih0 ih1 =>
    intro k₂ N₂ h₂ hk cM
    have cN : Coherent (.pair α t₀ t₁) := (coherent_parDup (.dbl hn h0 h1) cM).1
    cases h₂ with
    | refl => exact ⟨_, _, 0, _, .refl _, .dbl hn h0 h1, NormJoin.refl _⟩
    | dbl _ s0 s1 =>
      exact dbl_dbl cN (coherent_parDup (.dbl hn s0 s1) cM).1
        (ih0 s0 (by omega) cM) (ih1 s1 (by omega) cM)
    | abs L hb =>
      exact dbl_join (fun _ _ _ e => by cases e) cN
        (coherent_parDup (ParDup.abs (b := true) L hb) cM).1
        (ih0 (.abs L hb) (by omega) cM) (ih1 (.abs L hb) (by omega) cM)
    | app ha hb =>
      exact dbl_join (fun _ _ _ e => by cases e) cN
        (coherent_parDup (ParDup.app (b := true) ha hb) cM).1
        (ih0 (.app ha hb) (by omega) cM) (ih1 (.app ha hb) (by omega) cM)
    | pair => exact absurd rfl (hn _ _ _)
  | @abs β b k t t' L hb ih =>
    intro k₂ N₂ h₂ hk cM
    by_cases hT : β = .T
    · exact parDupDiamond_T hT (.abs L hb) h₂
    cases h₂ with
    | refl => exact ⟨_, _, 0, _, .refl _, .abs L hb, NormJoin.refl _⟩
    | @dbl α k₀' k₁' _ s₀ s₁ hn' s0 s1 =>
      have cN : Coherent (.pair α s₀ s₁) := (coherent_parDup (.dbl hn' s0 s1) cM).1
      exact (dbl_join (fun _ _ _ e => by cases e) cN
        (coherent_parDup (ParDup.abs (b := true) L hb) cM).1
        (IH (k₀' + k) (by omega) s0 (.abs L hb) le_rfl cM)
        (IH (k₁' + k) (by omega) s1 (.abs L hb) le_rfl cM)).symm
    | @abs _ _ k₂' _ t'' L₂ hb₂ =>
      obtain ⟨Lc, hLc⟩ := cM.abs_inv
      refine parDupDiamond_abs hT (L ∪ L₂ ∪ Lc) cM hb hb₂ fun z hz => ?_
      simp only [Finset.mem_union, not_or] at hz
      exact ih z hz.1.1 (hb₂ z hz.1.2) (by omega) (hLc z hz.2)
  | @app β b k₁ k₂ t t' u u' ht hu iht ihu =>
    intro k₃ N₂ h₂ hk cM
    by_cases hT : β = .T
    · exact parDupDiamond_T hT (.app ht hu) h₂
    cases h₂ with
    | refl => exact ⟨_, _, 0, _, .refl _, .app ht hu, NormJoin.refl _⟩
    | @dbl α k₀' k₁' _ s₀ s₁ hn' s0 s1 =>
      have cN : Coherent (.pair α s₀ s₁) := (coherent_parDup (.dbl hn' s0 s1) cM).1
      exact (dbl_join (fun _ _ _ e => by cases e) cN
        (coherent_parDup (ParDup.app (b := true) ht hu) cM).1
        (IH (k₀' + (k₁ + k₂)) (by omega) s0 (.app ht hu) le_rfl cM)
        (IH (k₁' + (k₁ + k₂)) (by omega) s1 (.app ht hu) le_rfl cM)).symm
    | @app _ _ k₁'' k₂'' _ t'' _ u'' ht2 hu2 =>
      obtain ⟨ct, cu⟩ := Coherent.app_inv cM
      rw [show argLab t'' β = argLab t' β by rw [argLab_parDup ht2, argLab_parDup ht]] at hu2
      exact parDupDiamond_app hT ct cu ht hu ht2 (iht ht2 (by omega) ct) (ihu hu2 (by omega) cu)
  | @pair β b α k₁ k₂ a a' c c' ha hc iha ihc =>
    intro k₃ N₂ h₂ hk cM
    by_cases hT : β = .T
    · exact parDupDiamond_T hT (.pair ha hc) h₂
    cases h₂ with
    | refl => exact ⟨_, _, 0, _, .refl _, .pair ha hc, NormJoin.refl _⟩
    | dbl hn' => exact absurd rfl (hn' _ _ _)
    | @pair _ _ _ k₁'' k₂'' _ a'' _ c'' ha2 hc2 =>
      obtain ⟨-, ca, cc⟩ := cM.pair_inv
      obtain ⟨A₁, A₂, i₁, i₂, pa₁, pa₂, nja⟩ := iha ha2 (by omega) ca
      obtain ⟨C₁, C₂, l₁, l₂, pc₁, pc₂, njc⟩ := ihc hc2 (by omega) cc
      have q1 : ParDup β b (i₁ + l₁) (.pair α a' c') (.pair α A₁ C₁) := .pair pa₁ pc₁
      have q2 : ParDup β b (i₂ + l₂) (.pair α a'' c'') (.pair α A₂ C₂) := .pair pa₂ pc₂
      have c1 := (coherent_parDup q1 (coherent_parDup (.pair (b := b) ha hc) cM).1).1
      have c2 := (coherent_parDup q2 (coherent_parDup (.pair (b := b) ha2 hc2) cM).1).1
      exact ⟨_, _, _, _, q1, q2, NormJoin.pair hT c1 c2 nja njc⟩

end PChurchRosser

end SPEta
