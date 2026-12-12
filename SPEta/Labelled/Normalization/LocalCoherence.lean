import SPEta.Labelled.Rename
import SPEta.Labelled.Normalization.KeepsCoherent

/-!
# Local coherence of `NormStepAt` with `~`

`~` is `Sim β` (with parallel form `SimP β`), and `ψ` is `erase`. If `a ~ a'` and
`NormStepAt β a b`, then `NormStepAt β a' b'` for some `b'` with `b ~ b'`.

## Main results

* `CStep.exists_sim`: one step in context is simulated across `~`, for any rule whose root steps
  are;
* `simNormComm`: `SimNormComm β` for every `β`.

## Proof outline

* the redex is not transient (no step under `T`), and `~` only changes transient positions, so the
  redex of `a` is a redex of `a'` with the same rule;
* `Cancel`: the kept component goes up from `αi` to `β` (`SimP.mono`: a transient position stays
  transient; a position that becomes transient holds convertible terms);
* `AppDist`: the argument goes from `.nil` to the label of each copy, which is higher;
* `AbsDist`: same labels;
* `EtaN`: the side condition (`M₁ ~ n`, `M₂` an `x`-tree) is stated up to `~`, so it holds in `a'`
  with the same `n`;
* in context, a step in head position never lowers the argument's label (`argLab_le_cStep`), and
  under `λ` the reduct is built from one fresh variable and renamed (`SPEta.Labelled.Rename`).
-/

namespace SPEta

open PreTerm (openTerm closeRec)

set_option autoImplicit false

namespace LabSys

open LabTerm LTerm LabSys LabRename

lemma Sim.toSimP {β : Lab} {a b : LTerm} (h : Sim β a b) (ha : Coherent a) : SimP β a b := by
  rcases h with rfl | h
  · exact SimP.refl ha β
  · exact h

lemma _root_.SPEta.LabTerm.LTerm.openRec_fvar_eq_pair {k z : ℕ} {s a b : LTerm} {α : List Bool}
    (h : LTerm.openRec k (.fvar z) s = .pair α a b) : ∃ s₀ s₁, s = .pair α s₀ s₁ := by
  cases s with
  | bvar i => unfold LTerm.openRec at h; split_ifs at h
  | pair γ s₀ s₁ =>
    simp only [LTerm.openRec, LTerm.pair.injEq] at h
    exact ⟨s₀, s₁, by rw [h.1]⟩
  | _ => simp [LTerm.openRec] at h

lemma _root_.SPEta.LabTerm.LTerm.openRec_fvar_eq_app {k z : ℕ} {s a b : LTerm}
    (h : LTerm.openRec k (.fvar z) s = .app a b) : ∃ s₁ s₂, s = .app s₁ s₂ := by
  cases s with
  | bvar i => unfold LTerm.openRec at h; split_ifs at h
  | app s₁ s₂ => exact ⟨s₁, s₂, rfl⟩
  | _ => simp [LTerm.openRec] at h

lemma SimP.pair_inv {β : Lab} {α : List Bool} {a a' b b' : LTerm}
    (h : SimP β (.pair α a b) (.pair α a' b')) (hβ : β ≠ .T) :
    SimP (compLab α false β) a a' ∧ SimP (compLab α true β) b b' := by
  cases h with
  | tpos => exact absurd rfl hβ
  | pair _ _ _ h1 h2 => exact ⟨h1, h2⟩

lemma SimP.app_inv {β : Lab} {t t' u u' : LTerm}
    (h : SimP β (.app t u) (.app t' u')) (hβ : β ≠ .T) :
    SimP β t t' ∧ SimP (argLab t β) u u' := by
  cases h with
  | tpos => exact absurd rfl hβ
  | app _ h1 h2 => exact ⟨h1, h2⟩

/-- `x`-trees are closed under `~`. -/
lemma XTree.of_simP {x : ℕ} {ℓ : Lab} {m m' : LTerm} (h : XTree x ℓ m) (hs : SimP ℓ m m') :
    XTree x ℓ m' := by
  by_cases hT : ℓ = .T
  · subst hT
    obtain ⟨_, h2, h3⟩ := hs.T_inv
    exact .tconv rfl h2 (h3.symm.trans (XTree.conv_erase h))
  induction h generalizing m' with
  | var =>
    cases hs with
    | tpos => exact absurd rfl hT
    | fvar => exact .var
  | tconv h1 _ _ => exact absurd h1 hT
  | pair _ _ ih1 ih2 =>
    cases hs with
    | tpos => exact absurd rfl hT
    | pair _ _ _ k1 k2 =>
      exact .pair (ih1 k1 (by simp [compLab, hT])) (ih2 k2 (by simp [compLab, hT]))

/-- Build a step under `λ` from one fresh variable. -/
lemma cStep_sim_abs_close {r : Lab → LTerm → LTerm → Prop}
    (hrn : ∀ z y β t t', r β t t' → r β (rn z y t) (rn z y t')) {β : Lab} (hβ : β ≠ .T)
    {t' s b : LTerm} (L : Finset ℕ)
    (hlc : ∀ x ∉ L, Coherent (openTerm t' (.fvar x))) {z : ℕ} (hz : z ∉ LTerm.fv s)
    (hz' : z ∉ LTerm.fv t') (hb : CStep r β (openTerm s (.fvar z)) b)
    (hs : Sim β (openTerm t' (.fvar z)) b) (hzL : z ∉ L) :
    CStep r β (.abs s) (.abs (closeRec 0 z b)) ∧ Sim β (.abs t') (.abs (closeRec 0 z b)) := by
  have hblc : b.lc := by
    rcases hs with rfl | hs
    · exact (hlc z hzL).lc
    · exact hs.lc.2
  refine ⟨.abs ∅ _ _ (fun y _ => ?_), .inr (.abs L _ _ hβ (fun y hy => ?_))⟩
  · rw [openRec_closeRec z y hblc, ← rn_openTerm_fresh hz]
    exact CStep.rn z y (hrn z y) hb
  · rw [openRec_closeRec z y hblc, ← rn_openTerm_fresh hz']
    exact Sim.toSimP (Sim.rn z y hs) (by rw [rn_openTerm_fresh hz']; exact hlc y hy)

/-- A `NormRule` step at the root is simulated across `SimP` by one `NormStepAt` step. -/
lemma NormRule.exists_normStep_sim {β : Lab} {a b a' : LTerm} (hβ : β ≠ .T) (hr : NormRule β a b)
    (hs : SimP β a a') :
    ∃ b', NormStepAt β a' b' ∧ Sim β b b' := by
  have hA := hs.coherent
  rcases hr with (hc | hd | hl) | he
  · -- `Cancel`
    cases hc with
    | @mk α a₀ a₁ i hp =>
      cases hs with
      | tpos => exact absurd rfl hβ
      | @pair _ _ _ a₀' _ a₁' _ _ _ k0 k1 =>
        refine ⟨if i then a₁' else a₀', .root hβ (.inl (.inl (.mk i hp))), .inr ?_⟩
        have hle := compLab_le_of_pre hβ hp
        cases i
        · exact k0.mono hle
        · exact k1.mono hle
  · -- `AppDist`
    cases hd with
    | @mk α a₀ a₁ r =>
      cases hs with
      | tpos => exact absurd rfl hβ
      | @app _ _ f' _ r' _ kf kr =>
        cases kf with
        | tpos => exact absurd rfl hβ
        | @pair _ _ _ a₀' _ a₁' _ _ _ k0 k1 =>
          rw [argLab_pair_of_ne_T _ _ _ hβ] at kr
          refine ⟨.pair α (.app a₀' r') (.app a₁' r'), .root hβ (.inl (.inr (.inl .mk))),
            .inr (simP_pair hβ (coherent_of_normStep (.root hβ (.inl (.inr (.inl .mk)))) hA.1)
              (coherent_of_normStep (.root hβ (.inl (.inr (.inl .mk)))) hA.2)
              (.app (compLab_ne_T_of_ne_T hβ _ _) k0 (kr.mono (LabLe.nil_le _)))
              (.app (compLab_ne_T_of_ne_T hβ _ _) k1 (kr.mono (LabLe.nil_le _))))⟩
  · -- `AbsDist`
    cases hl with
    | @mk α x y =>
      cases hs with
      | tpos => exact absurd rfl hβ
      | abs L _ s _ kb =>
        obtain ⟨z, hz⟩ := exists_notMem_finset L
        have k := kb z hz
        change SimP β (.pair α (LTerm.openRec 0 (.fvar z) x) (LTerm.openRec 0 (.fvar z) y))
          (LTerm.openRec 0 (.fvar z) s) at k
        generalize hq : LTerm.openRec 0 (.fvar z) s = q at k
        cases k with
        | tpos => exact absurd rfl hβ
        | pair =>
          obtain ⟨s₀, s₁, rfl⟩ := openRec_fvar_eq_pair hq
          have kb' : ∀ w ∉ L, SimP (compLab α false β) (openTerm x (.fvar w))
              (openTerm s₀ (.fvar w)) ∧ SimP (compLab α true β) (openTerm y (.fvar w))
              (openTerm s₁ (.fvar w)) := fun w hw => SimP.pair_inv (kb w hw) hβ
          exact ⟨.pair α (.abs s₀) (.abs s₁), .root hβ (.inl (.inr (.inr .mk))),
            .inr (simP_pair hβ (coherent_of_normStep (.root hβ (.inl (.inr (.inr .mk)))) hA.1)
              (coherent_of_normStep (.root hβ (.inl (.inr (.inr .mk)))) hA.2)
              (.abs L _ _ (compLab_ne_T_of_ne_T hβ _ _) (fun w hw => (kb' w hw).1))
              (.abs L _ _ (compLab_ne_T_of_ne_T hβ _ _) (fun w hw => (kb' w hw).2)))⟩
  · -- `EtaN`
    cases he with
    | mk L hn hx =>
      rename_i m₁ m₂
      cases hs with
      | tpos => exact absurd rfl hβ
      | abs L' _ s _ kb =>
        obtain ⟨z, hz⟩ := exists_notMem_finset L'
        have k := kb z hz
        change SimP β (.app (LTerm.openRec 0 (.fvar z) m₁) (LTerm.openRec 0 (.fvar z) m₂))
          (LTerm.openRec 0 (.fvar z) s) at k
        generalize hq : LTerm.openRec 0 (.fvar z) s = q at k
        cases k with
        | tpos => exact absurd rfl hβ
        | app =>
          obtain ⟨s₁, s₂, rfl⟩ := openRec_fvar_eq_app hq
          refine ⟨_, .root hβ (.inr (.mk (L ∪ L') hn (fun x hx' => ?_))), .inl rfl⟩
          simp only [Finset.mem_union, not_or] at hx'
          obtain ⟨h1, h2, h3⟩ := hx x hx'.1
          obtain ⟨k1, k2⟩ := SimP.app_inv (kb x hx'.2) hβ
          refine ⟨h1, (Sim.equivalence β).trans (.inr k1.symm) h2, ?_⟩
          change XTree x (argLab (LTerm.openRec 0 (.fvar x) s₁) β)
            (LTerm.openRec 0 (.fvar x) s₂)
          rw [← k1.argLab_eq hβ]
          exact XTree.of_simP h3 k2

/-- **One step is simulated across `~`**, for any rule whose root steps are: the contexts only need
closure under renaming, `Coherent` kept, and head steps that never lower the argument's label. -/
theorem _root_.SPEta.LabTerm.CStep.exists_sim {r : Lab → LTerm → LTerm → Prop} (hsafe : HeadSafe r)
    (hrn : ∀ z y β t t', r β t t' → r β (rn z y t) (rn z y t'))
    (hcoh : ∀ {β t t'}, CStep r β t t' → Coherent t → Coherent t')
    (hroot : ∀ {β a b a'}, β ≠ .T → r β a b → SimP β a a' → ∃ b', CStep r β a' b' ∧ Sim β b b')
    {β : Lab} {a b : LTerm} (h : CStep r β a b) :
    ∀ {a' : LTerm}, SimP β a a' → ∃ b', CStep r β a' b' ∧ Sim β b b' := by
  induction h with
  | root hβ hr => exact fun hs => hroot hβ hr hs
  | abs L t t' hst ih =>
    intro a' hs
    have hβ := CStep.ne_T (CStep.abs L t t' hst)
    have hA' := hcoh (CStep.abs L t t' hst) hs.coherent.1
    obtain ⟨L₀, hL₀⟩ := hA'.abs_inv
    cases hs with
    | tpos => exact absurd rfl hβ
    | abs L' _ s _ kb =>
      fresh z ∉ L ∪ L' ∪ L₀ ∪ LTerm.fv s ∪ LTerm.fv t' with ⟨hz1, hz2, hz3, hz4, hz5⟩
      obtain ⟨bz, hbz, hsz⟩ := ih z hz1 (kb z hz2)
      obtain ⟨h1, h2⟩ := cStep_sim_abs_close hrn hβ L₀ hL₀ hz4 hz5 hbz hsz hz3
      exact ⟨_, h1, h2⟩
  | @appL β t t' u h₀ ih =>
    intro a' hs
    have hβ := CStep.ne_T h₀
    cases hs with
    | tpos => exact absurd rfl hβ
    | @app _ _ t₁ _ u₁ _ k1 k2 =>
      obtain ⟨t₁', s1, e1⟩ := ih k1
      exact ⟨.app t₁' u₁, .appL s1, .inr (.app hβ (Sim.toSimP e1 (hcoh h₀ k1.coherent.1))
        (k2.mono (argLab_le_cStep hsafe h₀)))⟩
  | @appR β t u u' h₀ ih =>
    intro a' hs
    have hβ := CStep.ne_T (CStep.appR (t := t) h₀)
    cases hs with
    | tpos => exact absurd rfl hβ
    | @app _ _ t₁ _ u₁ _ k1 k2 =>
      obtain ⟨u₁', s1, e1⟩ := ih k2
      refine ⟨.app t₁ u₁', .appR ?_, .inr (.app hβ k1 (Sim.toSimP e1 (hcoh h₀ k2.coherent.1)))⟩
      rw [← k1.argLab_eq hβ]; exact s1
  | @pairL β α a a' b h₀ ih =>
    intro a'' hs
    have hA := hs.coherent
    have hβ := CStep.ne_T (CStep.pairL (b := b) h₀)
    cases hs with
    | tpos => exact absurd rfl hβ
    | @pair _ _ _ a₁ _ b₁ _ _ _ k1 k2 =>
      obtain ⟨a₁', s1, e1⟩ := ih k1
      exact ⟨.pair α a₁' b₁, .pairL s1, .inr (simP_pair hβ (hcoh (.pairL h₀) hA.1)
        (hcoh (.pairL s1) hA.2) (Sim.toSimP e1 (hcoh h₀ k1.coherent.1)) k2)⟩
  | @pairR β α a b b' h₀ ih =>
    intro a'' hs
    have hA := hs.coherent
    have hβ := CStep.ne_T (CStep.pairR (a := a) h₀)
    cases hs with
    | tpos => exact absurd rfl hβ
    | @pair _ _ _ a₁ _ b₁ _ _ _ k1 k2 =>
      obtain ⟨b₁', s1, e1⟩ := ih k2
      exact ⟨.pair α a₁ b₁', .pairR s1, .inr (simP_pair hβ (hcoh (.pairR h₀) hA.1)
        (hcoh (.pairR s1) hA.2) k1 (Sim.toSimP e1 (hcoh h₀ k2.coherent.1)))⟩

/-- A `NormRule` step in context is simulated across `SimP` by one `NormStepAt` step. -/
theorem normStep_exists_sim {β : Lab} {a b : LTerm} (h : CStep NormRule β a b) :
    ∀ {a' : LTerm}, SimP β a a' → ∃ b', NormStepAt β a' b' ∧ Sim β b b' :=
  CStep.exists_sim headSafe_normRule (fun z y _ _ _ h => normRule_rn z y h)
    (fun h ha => coherent_of_normStep h ha)
    (fun hβ hr hs => NormRule.exists_normStep_sim hβ hr hs) h

/-- Local coherence of `NormStepAt β` with `~`. -/
theorem simNormComm (β : Lab) : SimNormComm β := by
  intro a a' b hs h
  rcases hs with rfl | hs
  · exact ⟨b, h, .inl rfl⟩
  · exact normStep_exists_sim h hs

end LabSys

end SPEta
