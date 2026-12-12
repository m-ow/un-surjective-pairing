import SPEta.RProjectionPlus.RawPHelpers
import SPEta.PProjection.Result

/-!
# One `DupStep` against a `SplitDev true` derivation: the induction

## Main results

* `dupStepComm : SplitDev true m β M d → DupStepComm m β M d` (`DupStepComm` is defined in
  `RProjectionPlus.RawPHelpers`), by induction on the `SplitDev` derivation, by cases: congruences
  (`abs`, `app`, `pair`), `beta` (step in the body: `RProjectionPlus.chainCatchesUp_subst`; in the
  argument: `RProjectionPlus.chainCatchesUp_openTerm_arg`; on the `λ`: `AppDist` then root), a
  `DupStep` at the root or on a head (`AppDist` re-rooting, then `root_case`), separators
  (`prj_sep`, `d_sep`), steps inside `t`/`u`/`x` of a base rule (`x` sits at `(tail β).cons b = β`),
  steps inside a component of a split (recursive split rule), and the `dev` inclusion (spine steps
  re-rooted, argument steps by the IH in the same tag). Conclusions stay in the same tag.
* `parSplit_dupStep` (tag `.tm`, any label), `parSplit_dupStep_bridgeCatchesUp` (at `.nil`, with
  `PProjection.BridgeCatchesUp d' d`), and `parSplit_dupStep_dupReach` (one `DupStep` through
  `PProjection.dupReach_of_bridgeCatchesUp` with `PProjection.dupStepReach`: `DupReach dN d'N`
  on the normal forms).
-/

namespace SPEta

open PreTerm (openTerm closeRec)

set_option autoImplicit false

namespace Confluence

open LabTerm LTerm LabSys LabRename Relation RProjectionPlus
open RProjection (MoveSim MoveAll argLab_le_reflTransGen_normStep)
open RProjectionPlus

lemma bnd_nf {β ℓ : Lab} (hβ : β ≠ .T) {X : LTerm} (hf : ¬ FixedHead X)
    (h : LabLe ℓ (argLab X β)) : LabLe ℓ .nil := by
  rwa [RProjectionPlus.argLab_ne_T_of hβ hf] at h

/-- The split cases `fsplit`/`ssplit` of `dupStepComm` (`prj b [P₀,P₁]_{bγ}`), uniformly in `b`:
the step is in a component; the IH on that premise, then `chainCatchesUp_pair`. -/
lemma dupStepComm_split (b : Bool) {β : Lab} {γ : List Bool} {P₀ P₁ R₀ R₁ : LTerm} (hβ : β ≠ .T)
    (c : Conv (erase P₀) (erase P₁))
    (h0 : SplitDev true (prjTag b) (.fin (γ ++ [false])) (.app (prj b) P₀) R₀)
    (h1 : SplitDev true (prjTag b) (.fin (γ ++ [true])) (.app (prj b) P₁) R₁)
    (ih0 : DupStepComm (prjTag b) (.fin (γ ++ [false])) (.app (prj b) P₀) R₀)
    (ih1 : DupStepComm (prjTag b) (.fin (γ ++ [true])) (.app (prj b) P₁) R₁) :
    DupStepComm (prjTag b) β (.app (prj b) (.pair (b :: γ) P₀ P₁)) (.pair γ R₀ R₁) := by
  intro cM wM M' hs
  obtain ⟨P, P', hM, rfl, hs'⟩ := argDupStep_prj.1 hs
  obtain rfl := (LTerm.app.inj hM).2
  have hS := splitDev_split b rfl hβ c h0 h1
  have bnd : ∀ ℓ, LabLe ℓ (argLab (.app (prj b) P') β) → LabLe ℓ .nil :=
    fun ℓ h => bnd_nf hβ (not_fixed_prj b P') h
  obtain ⟨_, cP₀, cP₁⟩ := (Coherent.app_inv cM).2.pair_inv
  have hpre : Pre γ β := (hS.wf wM).1.resolve_left hβ
  have cd := hS.coherent.2
  obtain ⟨e, wF, wP⟩ := prj_pre hβ wM
  cases hs' with
  | root _ r => cases r with
    | mk _ hn => exact absurd rfl (hn _ _ _)
  | pairL hs₀ =>
    rw [e false] at hs₀
    obtain ⟨M₀, d₀, n₀, p₀, k₀, w₀⟩ :=
      ih0 (.app (coherent_prj b) cP₀) (wF false P₀ wP.2.1) _
          (argDupStep_prj.2 ⟨P₀, _, rfl, rfl, hs₀⟩)
    obtain ⟨Q, Q', hQ, rfl, n₀⟩ := argNormSteps_prj.1 n₀
    obtain rfl := (LTerm.app.inj hQ).2
    have cv : Conv (erase Q') (erase P₁) := by
      have := conv_reflTransGen_normStep (coherent_dupStep hs₀ cP₀) n₀
      rw [← erase_dupStep hs₀] at this; exact this.symm.trans c
    have k0 : ChainCatchesUp (compLab γ false β) .nil d₀ R₀ := by
      rw [compLab_of hβ]; exact k₀ .nil (LabLe.nil_le _) (LabLe.nil_le _)
    have w1 : Wf (compLab γ true β) R₁ := by
      rw [compLab_of hβ]; exact h1.wf (wF true P₁ wP.2.2)
    refine ⟨.app (prj b) (.pair (b :: γ) Q' P₁), .pair γ d₀ R₁,
      argNormSteps_prj.2 ⟨_, _, rfl, rfl, reflTransGen_map (fun w => .pair (b :: γ) w P₁)
        (fun _ _ s => .pairL (by rw [e false]; exact s)) n₀⟩, splitDev_split b rfl hβ cv p₀ h1, ?_,
      wf_prj.2 ⟨wP.1, by rw [e false]; exact wf_prj.1 w₀, wP.2.2⟩⟩
    intro ℓ _ h2
    exact (RProjectionPlus.chainCatchesUp_pair hβ k0
        (ChainCatchesUp.refl (chainTerm_nil w1)) cd hpre).weaken (bnd ℓ h2)
  | pairR hs₁ =>
    rw [e true] at hs₁
    obtain ⟨M₁, d₁, n₁, p₁, k₁, w₁⟩ :=
      ih1 (.app (coherent_prj b) cP₁) (wF true P₁ wP.2.2) _
          (argDupStep_prj.2 ⟨P₁, _, rfl, rfl, hs₁⟩)
    obtain ⟨Q, Q', hQ, rfl, n₁⟩ := argNormSteps_prj.1 n₁
    obtain rfl := (LTerm.app.inj hQ).2
    have cv : Conv (erase P₀) (erase Q') := by
      have := conv_reflTransGen_normStep (coherent_dupStep hs₁ cP₁) n₁
      rw [← erase_dupStep hs₁] at this; exact c.trans this
    have k1 : ChainCatchesUp (compLab γ true β) .nil d₁ R₁ := by
      rw [compLab_of hβ]; exact k₁ .nil (LabLe.nil_le _) (LabLe.nil_le _)
    have w0 : Wf (compLab γ false β) R₀ := by
      rw [compLab_of hβ]; exact h0.wf (wF false P₀ wP.2.1)
    refine ⟨.app (prj b) (.pair (b :: γ) P₀ Q'), .pair γ R₀ d₁,
      argNormSteps_prj.2 ⟨_, _, rfl, rfl, reflTransGen_map (fun w => .pair (b :: γ) P₀ w)
        (fun _ _ s => .pairR (by rw [e true]; exact s)) n₁⟩, splitDev_split b rfl hβ cv h0 p₁, ?_,
      wf_prj.2 ⟨wP.1, wP.2.1, by rw [e true]; exact wf_prj.1 w₁⟩⟩
    intro ℓ _ h2
    exact (RProjectionPlus.chainCatchesUp_pair hβ
        (ChainCatchesUp.refl (chainTerm_nil w0)) k1 cd hpre).weaken (bnd ℓ h2)

/-- The split cases `lsplit`/`rsplit` of `dupStepComm` (`dApp b [P₀,P₁]_γ y`, that is
`D [P₀,P₁]_γ y` and `D y [P₀,P₁]_γ`), uniformly in `b`: as `dupStepComm_split`. -/
lemma dupStepComm_dsplit (b : Bool) {β : Lab} {γ : List Bool} {y P₀ P₁ R₀ R₁ : LTerm}
    (hβ : β ≠ .T) (hh : β.head = some b) (c : Conv (erase P₀) (erase P₁))
    (h0 : SplitDev true (sideTag b) (.fin (b :: γ ++ [false])) (dApp b P₀ y) R₀)
    (h1 : SplitDev true (sideTag b) (.fin (b :: γ ++ [true])) (dApp b P₁ y) R₁)
    (ih0 : DupStepComm (sideTag b) (.fin (b :: γ ++ [false])) (dApp b P₀ y) R₀)
    (ih1 : DupStepComm (sideTag b) (.fin (b :: γ ++ [true])) (dApp b P₁ y) R₁) :
    DupStepComm (sideTag b) β (dApp b (.pair γ P₀ P₁) y) (.pair (b :: γ) R₀ R₁) := by
  intro cM wM M' hs
  obtain ⟨P, P', y', hM, rfl, hs'⟩ := argDupStep_side.1 hs
  obtain ⟨rfl, rfl⟩ := dApp_inj.1 hM
  have hS := splitDev_dsplit b rfl hβ hh c h0 h1
  have bnd : ∀ ℓ, LabLe ℓ (argLab (dApp b P' y) β) → LabLe ℓ .nil :=
    fun ℓ h => bnd_nf hβ (not_fixed_dApp b P' y) h
  obtain ⟨cK, cy⟩ := coherent_dApp.1 cM
  obtain ⟨_, cP₀, cP₁⟩ := cK.pair_inv
  have hpre : Pre (b :: γ) β := (hS.wf wM).1.resolve_left hβ
  have cd := hS.coherent.2
  obtain ⟨wK, wy⟩ := wf_dApp.1 wM
  obtain ⟨-, e, wP⟩ := dsplit_pre b hβ hh γ y
  cases hs' with
  | root _ r => cases r with
    | mk _ hn => exact absurd rfl (hn _ _ _)
  | pairL hs₀ =>
    rw [e false] at hs₀
    obtain ⟨M₀, d₀, a₀, p₀, k₀, w₀⟩ :=
      ih0 (coherent_dApp.2 ⟨cP₀, cy⟩) (wP false P₀ wK.2.1) _
        (argDupStep_side.2 ⟨P₀, _, y, rfl, rfl, hs₀⟩)
    obtain ⟨Q, Q', y₀, hQ, rfl, n₀⟩ := argNormSteps_side.1 a₀
    obtain ⟨rfl, rfl⟩ := dApp_inj.1 hQ
    have cv : Conv (erase Q') (erase P₁) := by
      have := conv_reflTransGen_normStep (coherent_dupStep hs₀ cP₀) n₀
      rw [← erase_dupStep hs₀] at this; exact this.symm.trans c
    have k0 : ChainCatchesUp (compLab (b :: γ) false β) .nil d₀ R₀ := by
      rw [compLab_of hβ]; exact k₀ .nil (LabLe.nil_le _) (LabLe.nil_le _)
    have w1 : Wf (compLab (b :: γ) true β) R₁ := by
      rw [compLab_of hβ]; exact h1.wf (wP true P₁ wK.2.2)
    refine ⟨dApp b (.pair γ Q' P₁) y, .pair (b :: γ) d₀ R₁,
      argNormSteps_side.2 ⟨_, _, y, rfl, rfl, reflTransGen_map (fun w => .pair γ w P₁)
        (fun _ _ s => .pairL (by rw [e false]; exact s)) n₀⟩,
      splitDev_dsplit b rfl hβ hh cv p₀ h1, ?_,
      wf_dApp.2 ⟨⟨wK.1, by rw [e false]; exact (wf_dApp.1 w₀).1, wK.2.2⟩, wy⟩⟩
    intro ℓ _ h2
    exact (RProjectionPlus.chainCatchesUp_pair hβ k0
        (ChainCatchesUp.refl (chainTerm_nil w1)) cd hpre).weaken (bnd ℓ h2)
  | pairR hs₁ =>
    rw [e true] at hs₁
    obtain ⟨M₁, d₁, a₁, p₁, k₁, w₁⟩ :=
      ih1 (coherent_dApp.2 ⟨cP₁, cy⟩) (wP true P₁ wK.2.2) _
        (argDupStep_side.2 ⟨P₁, _, y, rfl, rfl, hs₁⟩)
    obtain ⟨Q, Q', y₀, hQ, rfl, n₁⟩ := argNormSteps_side.1 a₁
    obtain ⟨rfl, rfl⟩ := dApp_inj.1 hQ
    have cv : Conv (erase P₀) (erase Q') := by
      have := conv_reflTransGen_normStep (coherent_dupStep hs₁ cP₁) n₁
      rw [← erase_dupStep hs₁] at this; exact c.trans this
    have k1 : ChainCatchesUp (compLab (b :: γ) true β) .nil d₁ R₁ := by
      rw [compLab_of hβ]; exact k₁ .nil (LabLe.nil_le _) (LabLe.nil_le _)
    have w0 : Wf (compLab (b :: γ) false β) R₀ := by
      rw [compLab_of hβ]; exact h0.wf (wP false P₀ wK.2.1)
    refine ⟨dApp b (.pair γ P₀ Q') y, .pair (b :: γ) R₀ d₁,
      argNormSteps_side.2 ⟨_, _, y, rfl, rfl, reflTransGen_map (fun w => .pair γ P₀ w)
        (fun _ _ s => .pairR (by rw [e true]; exact s)) n₁⟩,
      splitDev_dsplit b rfl hβ hh cv h0 p₁, ?_,
      wf_dApp.2 ⟨⟨wK.1, wK.2.1, by rw [e true]; exact (wf_dApp.1 w₁).1⟩, wy⟩⟩
    intro ℓ _ h2
    exact (RProjectionPlus.chainCatchesUp_pair hβ
        (ChainCatchesUp.refl (chainTerm_nil w0)) k1 cd hpre).weaken (bnd ℓ h2)

/-- The base cases `lbase`/`rbase` of `dupStepComm` (`dApp b (prj b x) y`, that is `D (F x) y` and
`D y (S x)`), uniformly in `b`: the step is on `prj b x` (separator) or inside `x`. -/
lemma dupStepComm_dbase (b : Bool) {β : Lab} {x x' y : LTerm} (hβ : β ≠ .T)
    (hh : β.head = some b) (cy : Coherent y) (cv : Conv (erase (.app (prj (!b)) x)) (erase y))
    (hx : SplitDev true .tm β x x') (ih : DupStepComm .tm β x x') :
    DupStepComm (sideTag b) β (dApp b (.app (prj b) x) y) x' := by
  intro cM wM M' hs
  obtain ⟨P, P', y', hM, rfl, hs'⟩ := argDupStep_side.1 hs
  obtain ⟨rfl, rfl⟩ := dApp_inj.1 hM
  have hL := splitDev_dbase b hβ hh cy cv hx
  have bnd : ∀ ℓ, LabLe ℓ (argLab (dApp b P' y) β) → LabLe ℓ .nil :=
    fun ℓ h => bnd_nf hβ (not_fixed_dApp b P' y) h
  have sc := side_cons b hβ hh
  rcases atom_spine (by cases b <;> simp [prj]) hs' with ⟨α, hp, _, _, n⟩ | ⟨x₁, rfl, hsx⟩
  · obtain ⟨P'', d', n', p, k, w⟩ := d_sep b hβ hh hL wM hp
    exact ⟨_, d', argNormSteps_side.2 ⟨P', P'', y, rfl, rfl, n.trans n'⟩, p,
      fun ℓ _ h2 => k.weaken (bnd ℓ h2), w⟩
  · rw [argLab_prj, sc] at hsx
    have cx : Coherent x := (coherent_dApp.1 cM).1.app_inv.2
    have wx : Wf β x := by have h := wf_prj.1 (wf_dApp.1 wM).1; rwa [sc] at h
    obtain ⟨x₂, dx, n, p, k, w₂⟩ := ih cx wx x₁ hsx
    have cvx : Conv (erase x₂) (erase x) := by
      have := conv_reflTransGen_normStep (coherent_dupStep hsx cx) n
      rw [← erase_dupStep hsx] at this; exact this.symm
    refine ⟨dApp b (.app (prj b) x₂) y, dx,
      argNormSteps_side.2 ⟨_, _, y, rfl, rfl, reflTransGen_map (fun w => .app (prj b) w)
        (fun _ _ s => .appR (by rw [argLab_prj, sc]; exact s)) n⟩,
      splitDev_dbase b hβ hh cy
          (Conv.lr_cond (erase_lc (coherent_prj (!b)).lc) cvx.symm cv (.refl _)) p,
      fun ℓ _ h2 => (k .nil (LabLe.nil_le _) (LabLe.nil_le _)).weaken (bnd ℓ h2),
      wf_dApp.2 ⟨wf_prj.2 (by rw [sc]; exact w₂), (wf_dApp.1 wM).2⟩⟩

/-- The base cases `fbase`/`sbase` of `dupStepComm` (`F (D x y)`, `S (D y x)`), uniformly in
`b`: the step is a separator, or inside `x` (a step inside `y` would be at label `T`). -/
lemma dupStepComm_prjBase (b : Bool) {β : Lab} {x x' y : LTerm} (hβ : β ≠ .T)
    (hx : SplitDev true .tm β x x') (cy : Coherent y) (ih : DupStepComm .tm β x x') :
    DupStepComm (prjTag b) β (.app (prj b) (dApp b x y)) x' := by
  intro cM wM M' hs
  obtain ⟨P, P', hM, rfl, hs'⟩ := argDupStep_prj.1 hs
  obtain rfl := (LTerm.app.inj hM).2
  have bnd : ∀ ℓ, LabLe ℓ (argLab (.app (prj b) P') β) → LabLe ℓ .nil :=
    fun ℓ h => bnd_nf hβ (not_fixed_prj b P') h
  have sc := sideLab_cons b hβ
  rcases dspine_dApp b hs' with ⟨α, hp, _, n⟩ | ⟨x₁, rfl, hsx⟩ | ⟨y₁, rfl, hsy⟩
  · obtain ⟨P'', d', n', p, k, w⟩ := prj_sep b (splitDev_prjBase b hβ hx cy) wM hp
    exact ⟨.app (prj b) P'', d', argNormSteps_prj.2 ⟨P', P'', rfl, rfl, n.trans n'⟩, p,
      fun ℓ _ h2 => k.weaken (bnd ℓ h2), w⟩
  · rw [sc] at hsx
    have wx : Wf β x := by have h := (wf_dApp.1 (wf_prj.1 wM)).1; rwa [sc] at h
    obtain ⟨x₂, dx, n, p, k, w₂⟩ := ih (coherent_dApp.1 (Coherent.app_inv cM).2).1 wx x₁ hsx
    refine ⟨.app (prj b) (dApp b x₂ y), dx,
      argNormSteps_prj.2 ⟨_, _, rfl, rfl, reflTransGen_map (fun w => dApp b w y)
        (fun _ _ s => normStep_dApp_left b (by rw [sc]; exact s)) n⟩,
      splitDev_prjBase b hβ p cy,
      fun ℓ _ h2 => (k .nil (LabLe.nil_le _) (LabLe.nil_le _)).weaken (bnd ℓ h2),
      wf_prj.2 (wf_dApp.2 ⟨by rw [sc]; exact w₂, (wf_dApp.1 (wf_prj.1 wM)).2⟩)⟩
  · exact absurd (sideLab_not b (Lab.cons_ne_T b hβ) (Lab.head_cons b hβ)) (CStep.ne_T hsy)

/-- `DupStepComm` for an abstraction, from `DupStepComm` for its opened bodies. -/
lemma dupStepComm_abs (L : Finset ℕ) {β : Lab} (t t' : LTerm) (hβ : β ≠ .T)
    (hb : ∀ x ∉ L, SplitDev true .tm β (openTerm t (.fvar x)) (openTerm t' (.fvar x)))
    (ih : ∀ x ∉ L, DupStepComm .tm β (openTerm t (.fvar x)) (openTerm t' (.fvar x))) :
    DupStepComm .tm β (.abs t) (.abs t') := by
  intro cM wM M' hs
  change CStep DupStep _ _ _ at hs
  cases hs with
  | root _ r => cases r with
    | mk hp _ => exact root_concl hβ (.abs L t t' hβ hb) wM hp (by simp [FixedHead]) .refl
  | abs L₂ _ t₂ hs₂ =>
    obtain ⟨L₃, hL₃⟩ := cM.abs_inv
    fresh z ∉ L ∪ L₂ ∪ L₃ ∪ LTerm.fv t ∪ LTerm.fv t₂ ∪ LTerm.fv t' with
      ⟨zL, zL₂, zL₃, -, zt₂, zt'⟩
    obtain ⟨M'', d', n, p, k, wb⟩ :=
      ih z zL (hL₃ z zL₃) ((wf_openRec 0 z t _).2 wM.2) _ (hs₂ z zL₂)
    have l2 : (openTerm t₂ (.fvar z)).lc := (coherent_dupStep (hs₂ z zL₂) (hL₃ z zL₃)).lc
    have k0 := k .nil (LabLe.nil_le _) (LabLe.nil_le _)
    refine ⟨.abs (closeRec 0 z M''), .abs (closeRec 0 z d'),
      reflTransGen_normStep_abs_close zt₂ l2 n,
      parSplit_abs_close hβ (fv_closeRec z M'' 0)
          (by rw [openTerm_close p.coherent.1.lc]; exact p), ?_,
      RProjectionPlus.wf_abs_close p.coherent.1.lc wb⟩
    intro ℓ h1 _
    have w := RProjectionPlus.chainCatchesUp_abs (t := closeRec 0 z d')
        (w := openTerm t' (.fvar z)) hβ
      (fv_closeRec z d' 0) (by rw [openTerm_close p.coherent.2.lc]; exact k0)
      (by rw [openTerm_close p.coherent.2.lc]; exact p.coherent.2) (hb z zL).coherent.2
    rw [closeRec_openTerm_fvar zt'] at w
    exact w.weaken (bnd_nf hβ (by simp [FixedHead]) h1)

/-- `DupStepComm` for an application, from `DupStepComm` for the function and the argument. -/
lemma dupStepComm_app {β : Lab} {t t' u u' : LTerm} (hβ : β ≠ .T)
    (h1 : SplitDev true .tm β t t') (h2 : SplitDev true .tm (argLab t β) u u')
    (ih1 : DupStepComm .tm β t t') (ih2 : DupStepComm .tm (argLab t β) u u') :
    DupStepComm .tm β (.app t u) (.app t' u') := by
  intro cM wM M' hs
  change CStep DupStep _ _ _ at hs
  obtain ⟨ct, cu⟩ := Coherent.app_inv cM
  have hA : ParSplit true β (.app t u) (.app t' u') := .app hβ h1 h2
  cases hs with
  | root _ r => cases r with
    | mk hp _ => exact root_concl hβ hA wM hp (by simp [FixedHead]) .refl
  | @appL _ _ t₁ _ hs₁ =>
    rcases head_step hs₁ with hle | ⟨α, hp, hD, n⟩
    · obtain ⟨t₂, dt, n, p, k, w₂⟩ := ih1 ct wM.2.1 t₁ hs₁
      have k' := k (argLab t β) (LabLe.refl _) hle
      have hle2 : LabLe (argLab t β) (argLab t₂ β) := LabLe.trans hle
          (argLab_le_reflTransGen_normStep n)
      have wu' : Wf (argLab t β) u' := h2.wf wM.2.2
      refine ⟨.app t₂ u, .app dt u', reflTransGen_map (fun w => .app w u)
          (fun _ _ s => .appL s) n,
        .app hβ p (h2.mono hle2), ?_, ⟨trivial, w₂, wf_mono wM.2.2 hle2⟩⟩
      intro ℓ hℓ1 hℓ2
      have w := RProjectionPlus.chainCatchesUp_app hβ k'
        (ChainCatchesUp.refl (chainTerm_nil (wf_mono wu' (LabLe.trans hle2 (p.argLab_le hβ)))))
        p.coherent.2 h1.coherent.2 h2.coherent.2 h2.coherent.2 wu'
      exact w.weaken (app_bound hs₁ hℓ1 hℓ2)
    · exact root_concl hβ hA wM hp (RProjectionPlus.not_fixed_app hD)
        (reflTransGen_appDist_app hβ n)
  | appR hs₂ =>
    obtain ⟨u₂, du, n, p, k, w₂⟩ := ih2 cu wM.2.2 _ hs₂
    have k' := (k .nil (LabLe.nil_le _) (LabLe.nil_le _)).mono p.coherent.2 h2.coherent.2
      (h1.argLab_le hβ)
    refine ⟨.app t u₂, .app t' du, reflTransGen_map (fun w => .app t w) (fun _ _ s => .appR s) n,
      .app hβ h1 p, ?_, ⟨trivial, wM.2.1, w₂⟩⟩
    intro ℓ hℓ _
    exact (RProjectionPlus.chainCatchesUp_appR hβ h1.coherent.2
        (h1.wf wM.2.1) k' h2.coherent.2).weaken
      (LabLe.trans hℓ (argLab_app_parSplit hβ h1 u u'))

/-- `DupStepComm` for a pair, from `DupStepComm` for its components. -/
lemma dupStepComm_pair {β : Lab} {α : List Bool} {a a' b b' : LTerm} (hβ : β ≠ .T)
    (c1 : Conv (erase a) (erase b)) (c2 : Conv (erase a') (erase b'))
    (h1 : SplitDev true .tm (compLab α false β) a a')
    (h2 : SplitDev true .tm (compLab α true β) b b')
    (ih1 : DupStepComm .tm (compLab α false β) a a')
    (ih2 : DupStepComm .tm (compLab α true β) b b') :
    DupStepComm .tm β (.pair α a b) (.pair α a' b') := by
  intro cM wM M' hs
  change CStep DupStep _ _ _ at hs
  obtain ⟨_, ca, cb⟩ := cM.pair_inv
  have hpre : Pre α β := wM.1.resolve_left hβ
  have cd : Coherent (.pair α a' b') := (SplitDev.pair hβ c1 c2 h1 h2).coherent.2
  cases hs with
  | root _ r => cases r with
    | mk _ hn => exact absurd rfl (hn _ _ _)
  | pairL hs₁ =>
    obtain ⟨a₂, da, n, p, k, w₂⟩ := ih1 ca wM.2.1 _ hs₁
    have k0 := k .nil (LabLe.nil_le _) (LabLe.nil_le _)
    have cva : Conv (erase a) (erase a₂) := by
      rw [erase_dupStep hs₁]; exact conv_reflTransGen_normStep (coherent_dupStep hs₁ ca) n
    have cvd : Conv (erase da) (erase a') := k0.toCatchesUp.conv p.coherent.2 h1.coherent.2
    refine ⟨.pair α a₂ b, .pair α da b',
      reflTransGen_map (fun w => .pair α w b) (fun _ _ s => .pairL s) n,
      .pair hβ (cva.symm.trans c1) (cvd.trans c2) p h2, ?_, ⟨wM.1, w₂, wM.2.2⟩⟩
    intro ℓ hℓ _
    exact (RProjectionPlus.chainCatchesUp_pair hβ k0
        (ChainCatchesUp.refl (chainTerm_nil (h2.wf wM.2.2))) cd hpre).weaken
      (bnd_nf hβ (by simp [FixedHead]) hℓ)
  | pairR hs₂ =>
    obtain ⟨b₂, db, n, p, k, w₂⟩ := ih2 cb wM.2.2 _ hs₂
    have k0 := k .nil (LabLe.nil_le _) (LabLe.nil_le _)
    have cvb : Conv (erase b) (erase b₂) := by
      rw [erase_dupStep hs₂]; exact conv_reflTransGen_normStep (coherent_dupStep hs₂ cb) n
    have cvd : Conv (erase db) (erase b') := k0.toCatchesUp.conv p.coherent.2 h2.coherent.2
    refine ⟨.pair α a b₂, .pair α a' db,
      reflTransGen_map (fun w => .pair α a w) (fun _ _ s => .pairR s) n,
      .pair hβ (c1.trans cvb) (c2.trans cvd.symm) h1 p, ?_, ⟨wM.1, wM.2.1, w₂⟩⟩
    intro ℓ hℓ _
    exact (RProjectionPlus.chainCatchesUp_pair hβ
        (ChainCatchesUp.refl (chainTerm_nil (h1.wf wM.2.1))) k0 cd hpre).weaken
      (bnd_nf hβ (by simp [FixedHead]) hℓ)

/-- `DupStepComm` for a `β`-redex `(λ t) u`, from `DupStepComm` for the opened bodies and for
the argument. -/
lemma dupStepComm_beta (L : Finset ℕ) {β : Lab} {t t' u u' : LTerm} (hβ : β ≠ .T)
    (hb : ∀ x ∉ L, SplitDev true .tm β (openTerm t (.fvar x)) (openTerm t' (.fvar x)))
    (hu : SplitDev true .tm .nil u u')
    (ihb : ∀ x ∉ L, DupStepComm .tm β (openTerm t (.fvar x)) (openTerm t' (.fvar x)))
    (ihu : DupStepComm .tm .nil u u') :
    DupStepComm .tm β (.app (.abs t) u) (openTerm t' u') := by
  intro cM wM M' hs
  change CStep DupStep _ _ _ at hs
  obtain ⟨cl, cu⟩ := Coherent.app_inv cM
  have hM : ParSplit true β (.app (.abs t) u) (openTerm t' u') := .beta L hβ hb hu
  have habs : ParSplit true β (.abs t) (.abs t') := .abs L t t' hβ hb
  have eu : argLab (.abs t) β = .nil := by simp [argLab, hβ]
  have wu : Wf .nil u := by have := wM.2.2; rwa [eu] at this
  cases hs with
  | root _ r => cases r with
    | mk hp _ => exact root_concl hβ hM wM hp (by simp [FixedHead]) .refl
  | appL hs₁ =>
    cases hs₁ with
    | root _ r => cases r with
      | mk hp _ => exact root_concl hβ hM wM hp (by simp [FixedHead]) (.single (appDist_step hβ))
    | abs L₂ _ t₂ hs₂ =>
      obtain ⟨L₃, hL₃⟩ := cl.abs_inv
      fresh z ∉ L ∪ L₂ ∪ L₃ ∪ LTerm.fv t ∪ LTerm.fv t₂ ∪ LTerm.fv t' with
        ⟨zL, zL₂, zL₃, -, zt₂, zt'⟩
      obtain ⟨B, db, n, p, k, wB⟩ :=
        ihb z zL (hL₃ z zL₃) ((wf_openRec 0 z t _).2 wM.2.1.2) _ (hs₂ z zL₂)
      have l2 : (openTerm t₂ (.fvar z)).lc := (coherent_dupStep (hs₂ z zL₂) (hL₃ z zL₃)).lc
      have k0 := k .nil (LabLe.nil_le _) (LabLe.nil_le _)
      have pa := parSplit_abs_close hβ (fv_closeRec z B 0)
          (by rw [openTerm_close p.coherent.1.lc]; exact p)
      obtain ⟨s', e', L', hL'⟩ := SplitDev.abs_inv hβ pa
      cases e'
      refine ⟨.app (.abs (closeRec 0 z B)) u, openTerm (closeRec 0 z db) u',
        reflTransGen_map (fun w => .app w u) (fun _ _ s => .appL s)
          (reflTransGen_normStep_abs_close zt₂ l2 n),
        .beta L' hβ hL' hu, ?_,
        ⟨trivial, RProjectionPlus.wf_abs_close p.coherent.1.lc wB, wM.2.2⟩⟩
      intro ℓ hℓ _
      have wu' : Wf .nil u' := hu.wf wu
      have w := RProjectionPlus.chainCatchesUp_subst (z := z) hu.coherent.2 wu' k0 p.coherent.2
          (hb z zL).coherent.2
      have e1 : LabSys.lsubst z u' (openTerm t' (.fvar z)) = openTerm t' u' := by
        unfold LTerm.openTerm; exact lsubst_openTerm_fresh u' t' 0 zt'
      have e2 : LabSys.lsubst z u' db = openTerm (closeRec 0 z db) u' := by
        conv_lhs => rw [← openTerm_close (z := z) p.coherent.2.lc]
        unfold LTerm.openTerm; exact lsubst_openTerm_fresh u' _ 0 (fv_closeRec z db 0)
      rw [e1, e2] at w
      exact w.weaken (bnd_nf hβ (by simp [FixedHead]) hℓ)
  | @appR _ _ _ u₁ hs₂ =>
    have hs₂' : CStep DupStep .nil u u₁ := by rw [eu] at hs₂; exact hs₂
    obtain ⟨u₂, du, n, p, k, w₂⟩ := ihu cu wu _ hs₂'
    have k0 := k .nil (LabLe.nil_le _) (LabLe.nil_le _)
    refine ⟨.app (.abs t) u₂, openTerm t' du,
      reflTransGen_map (fun w => .app (.abs t) w) (fun _ _ s => .appR (by rw [eu]; exact s)) n,
      .beta L hβ hb p, ?_, ⟨trivial, wM.2.1, by rw [eu]; exact w₂⟩⟩
    intro ℓ hℓ _
    exact (RProjectionPlus.chainCatchesUp_openTerm_arg habs.coherent.2
        (habs.wf wM.2.1) p.coherent.2 hu.coherent.2 k0).weaken
      (bnd_nf hβ (by simp [FixedHead]) hℓ)

/-- `DupStepComm` at tag `.tm` from `DupStepComm` at a spine tag `m ≠ .tm`. -/
lemma dupStepComm_dev {m : Tag} {β : Lab} {M d : LTerm} (hm : m ≠ .tm)
    (h : SplitDev true m β M d) (ih : DupStepComm m β M d) : DupStepComm .tm β M d := by
  intro cM wM M' hs
  change CStep DupStep _ _ _ at hs
  have hβ := SplitDev.ne_T hm h
  have hD : ParSplit true β M d := .dev hm h
  cases m with
  | tm => exact absurd rfl hm
  | f =>
    obtain ⟨P, rfl⟩ := h.f_inv
    rcases atom_spine (.inr (.inl rfl)) hs with ⟨α, hp, hf, -, n⟩ | ⟨P', rfl, hs'⟩
    · exact root_concl hβ hD wM hp hf n
    · obtain ⟨M'', d', hN, p, k, w⟩ := ih cM wM _ ⟨P, P', rfl, rfl, hs'⟩
      exact ⟨M'', d', hN.toNorm, .dev hm p, k, w⟩
  | s =>
    obtain ⟨P, rfl⟩ := h.s_inv
    rcases atom_spine (.inr (.inr rfl)) hs with ⟨α, hp, hf, -, n⟩ | ⟨P', rfl, hs'⟩
    · exact root_concl hβ hD wM hp hf n
    · obtain ⟨M'', d', hN, p, k, w⟩ := ih cM wM _ ⟨P, P', rfl, rfl, hs'⟩
      exact ⟨M'', d', hN.toNorm, .dev hm p, k, w⟩
  | l =>
    obtain ⟨P, y, rfl, hh⟩ := h.l_inv
    rcases dspine hs with ⟨α, hp, hf, n⟩ | ⟨P', rfl, hs'⟩ | ⟨y', rfl, hs'⟩
    · exact root_concl hβ hD wM hp hf n
    · obtain ⟨M'', d', hN, p, k, w⟩ := ih cM wM _ ⟨P, P', y, rfl, rfl, hs'⟩
      exact ⟨M'', d', hN.toNorm, .dev hm p, k, w⟩
    · have : β.piSnd = .T := by rw [piSnd_head hβ hh]; simp
      exact absurd this (CStep.ne_T hs')
  | r =>
    obtain ⟨y, P, rfl, hh⟩ := h.r_inv
    rcases dspine hs with ⟨α, hp, hf, n⟩ | ⟨y', rfl, hs'⟩ | ⟨P', rfl, hs'⟩
    · exact root_concl hβ hD wM hp hf n
    · have : β.piFst = .T := by rw [piFst_head hβ hh]; simp
      exact absurd this (CStep.ne_T hs')
    · obtain ⟨M'', d', hN, p, k, w⟩ := ih cM wM _ ⟨y, P, P', rfl, rfl, hs'⟩
      exact ⟨M'', d', hN.toNorm, .dev hm p, k, w⟩

/-- `DupStepComm`, by induction on the `SplitDev true` derivation. -/
theorem dupStepComm {m : Tag} {β : Lab} {M d : LTerm}
    (h : SplitDev true m β M d) : DupStepComm m β M d := by
  induction h with
  | tpos =>
    intro _ _ M' hs
    exact absurd rfl (CStep.ne_T (show CStep DupStep .T _ M' from hs))
  | fvar _ hβ | D hβ | F hβ | S hβ =>
    intro _ wM M' hs
    change CStep DupStep _ _ _ at hs
    cases hs with
    | root _ r => cases r with
      | mk hp _ => exact root_concl hβ (by constructor!; exact hβ) wM hp (by simp [FixedHead]) .refl
  | abs L t t' hβ hb ih => exact dupStepComm_abs L t t' hβ hb ih
  | app hβ h1 h2 ih1 ih2 => exact dupStepComm_app hβ h1 h2 ih1 ih2
  | pair hβ c1 c2 h1 h2 ih1 ih2 => exact dupStepComm_pair hβ c1 c2 h1 h2 ih1 ih2
  | beta L hβ hb hu ihb ihu => exact dupStepComm_beta L hβ hb hu ihb ihu
  | dev hm h ih => exact dupStepComm_dev hm h ih
  | fbase hβ hx cy ih => exact dupStepComm_prjBase false hβ hx cy ih
  | sbase hβ cy hx ih => exact dupStepComm_prjBase true hβ hx cy ih
  | @lbase β x x' y hβ hh cy cv hx ih => exact dupStepComm_dbase false hβ hh cy cv hx ih
  | @rbase β x x' y hβ hh cy cv hx ih => exact dupStepComm_dbase true hβ hh cy cv hx ih
  | @fsplit β γ P₀ P₁ R₀ R₁ sq hβ c h0 h1 ih0 ih1 =>
    exact dupStepComm_split false hβ c h0 h1 ih0 ih1
  | @ssplit β γ P₀ P₁ R₀ R₁ sq hβ c h0 h1 ih0 ih1 => exact dupStepComm_split true hβ c h0 h1 ih0 ih1
  | @lsplit β γ y P₀ P₁ R₀ R₁ sq hβ hh c h0 h1 ih0 ih1 =>
    exact dupStepComm_dsplit false hβ hh c h0 h1 ih0 ih1
  | @rsplit β γ y P₀ P₁ R₀ R₁ sq hβ hh c h0 h1 ih0 ih1 =>
    exact dupStepComm_dsplit true hβ hh c h0 h1 ih0 ih1

/-! ## Corollaries -/

/-- `dupStepComm` for `ParSplit true` (tag `.tm`) at any label: one `DupStep` step `M → M'` (any
position, any index) from a `Wf` term (coherence comes from `ParSplit`). -/
theorem parSplit_dupStep {β : Lab} {M M' d : LTerm} (h : ParSplit true β M d) (wM : Wf β M)
    (hs : CStep DupStep β M M') :
    ∃ M'' d', ReflTransGen (NormStepAt β) M' M'' ∧ Wf β M'' ∧ ParSplit true β M'' d' ∧
      ChainCatchesUp β .nil d' d := by
  obtain ⟨M'', d', n, p, k, w⟩ := dupStepComm h h.coherent.1 wM M' hs
  exact ⟨M'', d', n, w, p, k .nil (LabLe.nil_le _) (LabLe.nil_le _)⟩

/-- `parSplit_dupStep` at `.nil` in the form that `PProjection.dupReach_of_bridgeCatchesUp`
consumes (`BridgeCatchesUp d' d`: `d'` reaches some `e` by `NormStepAt .nil`, and `d` reaches `e`
by `BridgeStep` steps). -/
theorem parSplit_dupStep_bridgeCatchesUp {M M' d : LTerm} (h : ParSplit true .nil M d)
    (wM : Wf .nil M) (hs : CStep DupStep .nil M M') :
    ∃ M'' d', ReflTransGen (NormStepAt .nil) M' M'' ∧ Wf .nil M'' ∧ ParSplit true .nil M'' d' ∧
      PProjection.BridgeCatchesUp d' d := by
  obtain ⟨M'', d', n, w, p, k⟩ := parSplit_dupStep h wM hs
  exact ⟨M'', d', n, w, p, chainCatchesUp_bridgeCatchesUp k h.coherent.2⟩

/-- `parSplit_dupStep` through the bridge: `DupReach dN d'N` on the normal forms (by
`PProjection.dupStepReach`). -/
theorem parSplit_dupStep_dupReach {M M' d : LTerm} (h : ParSplit true .nil M d) (wM : Wf .nil M)
    (hs : CStep DupStep .nil M M') :
    ∃ M'' d', ReflTransGen (NormStepAt .nil) M' M'' ∧ Wf .nil M'' ∧ ParSplit true .nil M'' d' ∧
      ∀ {dN d'N}, NormalFormAt .nil d dN → NormalFormAt .nil d' d'N →
        RProjection.DupReach dN d'N := by
  obtain ⟨M'', d', n, w, p, k⟩ := parSplit_dupStep_bridgeCatchesUp h wM hs
  exact ⟨M'', d', n, w, p, fun h1 h2 =>
    PProjection.dupReach_of_bridgeCatchesUp PProjection.dupStepReach k p.coherent.2
        h.coherent.2 h2 h1⟩

end Confluence

end SPEta
