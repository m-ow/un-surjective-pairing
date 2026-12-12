import SPEta.RProjectionPlus.RootCases

/-!
# `SplitDev` against `NormStepAt`: the induction, and the path

In this file `can` is `Cancel`, `η` is `EtaN`, `π`, `π₀`, `π₁` are the constants `.D`, `.F`, `.S`
(`π_b` is `prj b`), `[a,b]_α` is `.pair α a b`, and `P_i` are the components of a split pair.

## Main results

* `normComm`: a `SplitDev` derivation commutes with an `ArgNormStep` from its source (`NormComm`),
  by induction on `SplitDev`, uniformly in the tag and in `sp`; the conclusion is in the same tag;
* `parSplit_normStep`: one `NormStepAt .nil` step against `ParSplit sp .nil`, with
  `PProjection.BridgeCatchesUp` chains;
* `parSplit_normPath`: the same along `NormStepAt .nil` to the normal form, ending in `DupReach`. At
  `sp := false` this gives `RProjectionPlus.par_normPath` for `LabSys.Par`.

Cases beyond those of `LabSys.Par`:

* `dev`: a full `NormStepAt` step from a split/base source is an argument step
  (`argNormStep_of_dev`);
* `can` on the split pair (label raised): the target pair is projected by the same `can`
  (`Pre (γ++[i]) β`), the source becomes `π₀ P_i` / `π P_i y`, developed by the premise at the index
  label lifted with `SplitDev.mono_of_ne_T`;
* a step inside a component `P_j`: the induction hypothesis on the premise at the index label,
  then `chainCatchesUp_pair`;
* a step in the shared `y` does not exist (`y` sits at `.T`).
-/

namespace SPEta

open PreTerm (openTerm closeRec)

set_option autoImplicit false

namespace RProjectionPlus

variable {sp : Bool}

open LabTerm LTerm LabSys LabRename Relation RProjectionPlus RProjection

/-- The body case of `η`/`β`: `ChainCatchesUp` from an opened body `t'` at `z` to `w` gives it
from `t'` opened at `u'` to `closeRec 0 z w` opened at `u'`, for `u'` `Wf` at `.nil` (by
`RProjectionPlus.chainCatchesUp_subst`). -/
theorem chainCatchesUp_openTerm_body {β ℓh : Lab} {t' w u' : LTerm} {z : ℕ} (zt : z ∉ LTerm.fv t')
    (cu : Coherent u') (hW : Wf .nil u') (co : Coherent (openTerm t' (.fvar z)))
    (cw : Coherent w) (hk : ChainCatchesUp β ℓh (openTerm t' (.fvar z)) w) :
    ChainCatchesUp β ℓh (openTerm t' u') (openTerm (closeRec 0 z w) u') := by
  have e1 : openTerm t' u' = lsubst z u' (openTerm t' (.fvar z)) := by
    unfold LTerm.openTerm; exact (lsubst_openTerm_fresh u' t' 0 zt).symm
  have e2 : lsubst z u' w = openTerm (closeRec 0 z w) u' := by
    conv_lhs => rw [← openTerm_close (z := z) cw.lc]
    unfold LTerm.openTerm; exact lsubst_openTerm_fresh u' _ 0 (fv_closeRec z w 0)
  rw [e1, ← e2]
  exact chainCatchesUp_subst cu hW hk co cw

/-- Commutation of `SplitDev sp m β M d` with an `ArgNormStep` from `M`: from a `Coherent` source
`Wf` at `β`, every `ArgNormStep m β M M'` gives a `SplitResult`. -/
def NormComm (sp : Bool) (m : Tag) (β : Lab) (M d : LTerm) : Prop :=
  Coherent M → Wf β M → ∀ M', ArgNormStep m β M M' → SplitResult sp m β M M' d

lemma argNormStep_prj {b : Bool} {β : Lab} {M M' : LTerm} :
    ArgNormStep (prjTag b) β M M' ↔
      ∃ P P', M = .app (prj b) P ∧ M' = .app (prj b) P' ∧ NormStepAt (β.cons b) P P' := by
  cases b <;> rfl

lemma cancel_pre {b : Bool} {γ : List Bool} {i : Bool} {β : Lab}
    (h : Pre (b :: γ ++ [i]) (β.cons b)) : Pre (γ ++ [i]) β := by
  have := (pre_cons.1 (show Pre (b :: (γ ++ [i])) (β.cons b) from h)).2
  rwa [Lab.tail_cons] at this

/-- The split cases `fsplit`/`ssplit` of `normComm` (`π_b [P₀,P₁]_{bγ}`), uniformly in `b`: `can` on
the split pair (the target pair is projected by the same `can`), and a step inside a component (the
induction hypothesis on that premise, then `chainCatchesUp_pair`). -/
lemma normComm_split (b : Bool) {β : Lab} {γ : List Bool} {P₀ P₁ R₀ R₁ : LTerm} (sq : sp = true)
    (hβ : β ≠ .T) (c : Conv (erase P₀) (erase P₁))
    (h0 : SplitDev sp (prjTag b) (.fin (γ ++ [false])) (.app (prj b) P₀) R₀)
    (h1 : SplitDev sp (prjTag b) (.fin (γ ++ [true])) (.app (prj b) P₁) R₁)
    (ih0 : NormComm sp (prjTag b) (.fin (γ ++ [false])) (.app (prj b) P₀) R₀)
    (ih1 : NormComm sp (prjTag b) (.fin (γ ++ [true])) (.app (prj b) P₁) R₁) :
    NormComm sp (prjTag b) β (.app (prj b) (.pair (b :: γ) P₀ P₁)) (.pair γ R₀ R₁) := by
  intro cM wM M' hs
  obtain ⟨P, P', hM, rfl, hs'⟩ := argNormStep_prj.1 hs
  obtain rfl := (LTerm.app.inj hM).2
  have nfx := not_fixed_prj b (.pair (b :: γ) P₀ P₁)
  obtain ⟨_, cP₀, cP₁⟩ := (Coherent.app_inv cM).2.pair_inv
  have wd := (splitDev_split b sq hβ c h0 h1).wf wM
  have hpre : Pre γ β := wd.1.resolve_left hβ
  obtain ⟨e, wF, wP⟩ := prj_pre hβ wM
  cases hs' with
  | root _ r =>
    rcases r with (h | h | h) | h
    · cases h with
      | mk i hp =>
        have hp' := cancel_pre hp
        have hle := RProjection.labLe_fin hp'
        cases i
        · have w0 : Wf β R₀ := wf_mono (by have := wd.2.1; rwa [compLab_of hβ] at this) hle
          exact ⟨_, _, argNormSteps_prj.2 ⟨_, _, rfl, rfl, .refl⟩, h0.mono_of_ne_T hle hβ,
            (ChainCatchesUp.of_reflTransGen_normStep (.single (normStep_cancel_left hβ hp'))
                (chainTerm_nil w0)).of_notFixed hβ nfx⟩
        · have w1 : Wf β R₁ := wf_mono (by have := wd.2.2; rwa [compLab_of hβ] at this) hle
          exact ⟨_, _, argNormSteps_prj.2 ⟨_, _, rfl, rfl, .refl⟩, h1.mono_of_ne_T hle hβ,
            (ChainCatchesUp.of_reflTransGen_normStep (.single (normStep_cancel_right hβ hp'))
                (chainTerm_nil w1)).of_notFixed hβ nfx⟩
    · cases h
    · cases h
    · cases h
  | pairL hs₀ =>
    rw [e false] at hs₀
    obtain ⟨M₀, d₀, n₀, p₀, k₀⟩ :=
      ih0 (.app (coherent_prj b) cP₀) (wF false P₀ wP.2.1) _
          (argNormStep_prj.2 ⟨P₀, _, rfl, rfl, hs₀⟩)
    obtain ⟨Q, Q', hQ, rfl, n₀⟩ := argNormSteps_prj.1 n₀
    obtain rfl := (LTerm.app.inj hQ).2
    have cv : Conv (erase Q') (erase P₁) :=
        (conv_reflTransGen_normStep cP₀ (.head hs₀ n₀)).symm.trans c
    have k0 : ChainCatchesUp (compLab γ false β) .nil R₀ d₀ := by
      rw [compLab_of hβ]; exact k₀.weaken (LabLe.nil_le _)
    have hN := splitDev_split b sq hβ cv p₀ h1
    exact ⟨_, _, argNormSteps_prj.2 ⟨_, _, rfl, rfl, reflTransGen_map (fun w => .pair (b :: γ) w P₁)
        (fun _ _ s => .pairL (by rw [e false]; exact s)) n₀⟩, hN,
      (chainCatchesUp_pair hβ k0 (ChainCatchesUp.refl (chainTerm_nil wd.2.2)) hN.coherent.2
        hpre).of_notFixed hβ nfx⟩
  | pairR hs₁ =>
    rw [e true] at hs₁
    obtain ⟨M₁, d₁, n₁, p₁, k₁⟩ :=
      ih1 (.app (coherent_prj b) cP₁) (wF true P₁ wP.2.2) _
          (argNormStep_prj.2 ⟨P₁, _, rfl, rfl, hs₁⟩)
    obtain ⟨Q, Q', hQ, rfl, n₁⟩ := argNormSteps_prj.1 n₁
    obtain rfl := (LTerm.app.inj hQ).2
    have cv : Conv (erase P₀) (erase Q') := c.trans (conv_reflTransGen_normStep cP₁ (.head hs₁ n₁))
    have k1 : ChainCatchesUp (compLab γ true β) .nil R₁ d₁ := by
      rw [compLab_of hβ]; exact k₁.weaken (LabLe.nil_le _)
    have hN := splitDev_split b sq hβ cv h0 p₁
    exact ⟨_, _, argNormSteps_prj.2 ⟨_, _, rfl, rfl, reflTransGen_map (fun w => .pair (b :: γ) P₀ w)
        (fun _ _ s => .pairR (by rw [e true]; exact s)) n₁⟩, hN,
      (chainCatchesUp_pair hβ (ChainCatchesUp.refl (chainTerm_nil wd.2.1)) k1 hN.coherent.2
          hpre).of_notFixed hβ nfx⟩

lemma argNormStep_side {b : Bool} {β : Lab} {M M' : LTerm} :
    ArgNormStep (sideTag b) β M M' ↔ ∃ P P' y, M = dApp b P y ∧ M' = dApp b P' y ∧
      NormStepAt (sideLab b β) P P' := by
  cases b
  · rfl
  · exact ⟨fun ⟨y, P, P', h⟩ => ⟨P, P', y, h⟩, fun ⟨P, P', y, h⟩ => ⟨y, P, P', h⟩⟩

/-- The split cases `lsplit`/`rsplit` of `normComm` (`π [P₀,P₁]_γ y`, `π y [P₀,P₁]_γ`), uniformly in
`b`: as `normComm_split`. -/
lemma normComm_dsplit (b : Bool) {β : Lab} {γ : List Bool} {y P₀ P₁ R₀ R₁ : LTerm}
    (sq : sp = true) (hβ : β ≠ .T) (hh : β.head = some b) (c : Conv (erase P₀) (erase P₁))
    (h0 : SplitDev sp (sideTag b) (.fin (b :: γ ++ [false])) (dApp b P₀ y) R₀)
    (h1 : SplitDev sp (sideTag b) (.fin (b :: γ ++ [true])) (dApp b P₁ y) R₁)
    (ih0 : NormComm sp (sideTag b) (.fin (b :: γ ++ [false])) (dApp b P₀ y) R₀)
    (ih1 : NormComm sp (sideTag b) (.fin (b :: γ ++ [true])) (dApp b P₁ y) R₁) :
    NormComm sp (sideTag b) β (dApp b (.pair γ P₀ P₁) y) (.pair (b :: γ) R₀ R₁) := by
  intro cM wM M' hs
  obtain ⟨P, P', y', hM, rfl, hs'⟩ := argNormStep_side.1 hs
  obtain ⟨rfl, rfl⟩ := dApp_inj.1 hM
  have nfx := not_fixed_dApp b (.pair γ P₀ P₁) y
  obtain ⟨cK, cy⟩ := coherent_dApp.1 cM
  obtain ⟨_, cP₀, cP₁⟩ := cK.pair_inv
  have wd := (splitDev_dsplit b sq hβ hh c h0 h1).wf wM
  have hpre : Pre (b :: γ) β := wd.1.resolve_left hβ
  have wK := (wf_dApp.1 wM).1
  obtain ⟨hP, e, wP⟩ := dsplit_pre b hβ hh γ y
  cases hs' with
  | root _ r =>
    rcases r with (h | h | h) | h
    · cases h with
      | mk i hp =>
        rw [hP] at hp
        have hp' : Pre (b :: γ ++ [i]) β := pre_cons.2 ⟨hh, hp⟩
        have hle := RProjection.labLe_fin hp'
        cases i
        · have w0 : Wf β R₀ := wf_mono (by have := wd.2.1; rwa [compLab_of hβ] at this) hle
          exact ⟨_, _, argNormSteps_side.2 ⟨_, _, y, rfl, rfl, .refl⟩, h0.mono_of_ne_T hle hβ,
            (ChainCatchesUp.of_reflTransGen_normStep (.single (normStep_cancel_left hβ hp'))
                (chainTerm_nil w0)).of_notFixed hβ nfx⟩
        · have w1 : Wf β R₁ := wf_mono (by have := wd.2.2; rwa [compLab_of hβ] at this) hle
          exact ⟨_, _, argNormSteps_side.2 ⟨_, _, y, rfl, rfl, .refl⟩, h1.mono_of_ne_T hle hβ,
            (ChainCatchesUp.of_reflTransGen_normStep (.single (normStep_cancel_right hβ hp'))
                (chainTerm_nil w1)).of_notFixed hβ nfx⟩
    · cases h
    · cases h
    · cases h
  | pairL hs₀ =>
    rw [e false] at hs₀
    obtain ⟨M₀, d₀, a₀, p₀, k₀⟩ :=
      ih0 (coherent_dApp.2 ⟨cP₀, cy⟩) (wP false P₀ wK.2.1) _
        (argNormStep_side.2 ⟨P₀, _, y, rfl, rfl, hs₀⟩)
    obtain ⟨Q, Q', y₀, hQ, rfl, n₀⟩ := argNormSteps_side.1 a₀
    obtain ⟨rfl, rfl⟩ := dApp_inj.1 hQ
    have cv : Conv (erase Q') (erase P₁) :=
        (conv_reflTransGen_normStep cP₀ (.head hs₀ n₀)).symm.trans c
    have k0 : ChainCatchesUp (compLab (b :: γ) false β) .nil R₀ d₀ := by
      rw [compLab_of hβ]; exact k₀.weaken (LabLe.nil_le _)
    have hN := splitDev_dsplit b sq hβ hh cv p₀ h1
    exact ⟨_, _, argNormSteps_side.2 ⟨_, _, y, rfl, rfl, reflTransGen_map (fun w => .pair γ w P₁)
        (fun _ _ s => .pairL (by rw [e false]; exact s)) n₀⟩, hN,
      (chainCatchesUp_pair hβ k0 (ChainCatchesUp.refl (chainTerm_nil wd.2.2)) hN.coherent.2
        hpre).of_notFixed hβ nfx⟩
  | pairR hs₁ =>
    rw [e true] at hs₁
    obtain ⟨M₁, d₁, a₁, p₁, k₁⟩ :=
      ih1 (coherent_dApp.2 ⟨cP₁, cy⟩) (wP true P₁ wK.2.2) _
        (argNormStep_side.2 ⟨P₁, _, y, rfl, rfl, hs₁⟩)
    obtain ⟨Q, Q', y₀, hQ, rfl, n₁⟩ := argNormSteps_side.1 a₁
    obtain ⟨rfl, rfl⟩ := dApp_inj.1 hQ
    have cv : Conv (erase P₀) (erase Q') := c.trans (conv_reflTransGen_normStep cP₁ (.head hs₁ n₁))
    have k1 : ChainCatchesUp (compLab (b :: γ) true β) .nil R₁ d₁ := by
      rw [compLab_of hβ]; exact k₁.weaken (LabLe.nil_le _)
    have hN := splitDev_dsplit b sq hβ hh cv h0 p₁
    exact ⟨_, _, argNormSteps_side.2 ⟨_, _, y, rfl, rfl, reflTransGen_map (fun w => .pair γ P₀ w)
        (fun _ _ s => .pairR (by rw [e true]; exact s)) n₁⟩, hN,
      (chainCatchesUp_pair hβ (ChainCatchesUp.refl (chainTerm_nil wd.2.1)) k1 hN.coherent.2
          hpre).of_notFixed hβ nfx⟩

/-- The base cases `lbase`/`rbase` of `normComm` (`π (π₀ x) y`, `π y (π₁ x)`), uniformly in `b`: the
step is inside `x`. -/
lemma normComm_dbase (b : Bool) {β : Lab} {x x' y : LTerm} (hβ : β ≠ .T)
    (hh : β.head = some b) (cy : Coherent y) (hc : Conv (erase (.app (prj (!b)) x)) (erase y))
    (ih : NormComm sp .tm β x x') :
    NormComm sp (sideTag b) β (dApp b (.app (prj b) x) y) x' := by
  intro cM hw M' hs
  obtain ⟨P, P', y', hM, rfl, hs₂⟩ := argNormStep_side.1 hs
  obtain ⟨rfl, rfl⟩ := dApp_inj.1 hM
  have cx : Coherent x := (coherent_dApp.1 cM).1.app_inv.2
  have sc := side_cons b hβ hh
  have nfx := not_fixed_dApp b (.app (prj b) x) y
  cases hs₂ with
  | root _ r => exact (no_root_app (by cases b <;> simp [prj]) r).elim
  | appL hs₃ => cases b <;> first | exact (no_step_F hs₃).elim | exact (no_step_S hs₃).elim
  | appR hs₃ =>
    rw [argLab_prj, sc] at hs₃
    have wx : Wf β x := by have h := wf_prj.1 (wf_dApp.1 hw).1; rwa [sc] at h
    obtain ⟨x'', dx, n, p, k⟩ := ih cx wx _ hs₃
    have cv : Conv (erase x) (erase x'') := conv_reflTransGen_normStep cx (.head hs₃ n)
    exact ⟨_, dx, argNormSteps_side.2 ⟨_, _, y, rfl, rfl, reflTransGen_map (fun w => .app (prj b) w)
        (fun _ _ h => .appR (by rw [argLab_prj, sc]; exact h)) n⟩,
      splitDev_dbase b hβ hh cy ((Conv.appR (erase_lc (coherent_prj (!b)).lc) cv).symm.trans hc) p,
      (k.weaken (LabLe.nil_le _)).of_notFixed hβ nfx⟩

/-- The base cases `fbase`/`sbase` of `normComm` (`π₀ (π x y)`, `π₁ (π y x)`), uniformly in `b`:
a step inside `x` is followed, a step inside `y` is absorbed. -/
lemma normComm_prjBase (b : Bool) {β : Lab} {x x' y : LTerm} (hβ : β ≠ .T)
    (hx : SplitDev sp .tm β x x') (cy : Coherent y) (ih : NormComm sp .tm β x x') :
    NormComm sp (prjTag b) β (.app (prj b) (dApp b x y)) x' := by
  intro cM hw M' hs
  obtain ⟨P, P', hM, rfl, hs₁⟩ := argNormStep_prj.1 hs
  obtain rfl := (LTerm.app.inj hM).2
  have sc := sideLab_cons b hβ
  have nfx := not_fixed_prj b (dApp b x y)
  rcases normStep_dApp hs₁ with ⟨x₂, rfl, hs₂⟩ | ⟨y₂, rfl, hs₂⟩
  · rw [sc] at hs₂
    have wx : Wf β x := by have h := (wf_dApp.1 (wf_prj.1 hw)).1; rwa [sc] at h
    obtain ⟨x'', dx, n, p, k⟩ := ih (coherent_dApp.1 (Coherent.app_inv cM).2).1 wx _ hs₂
    exact ⟨_, dx, argNormSteps_prj.2 ⟨_, _, rfl, rfl, reflTransGen_map (fun w => dApp b w y)
        (fun _ _ h => normStep_dApp_left b (by rw [sc]; exact h)) n⟩, splitDev_prjBase b hβ p cy,
      (k.weaken (LabLe.nil_le _)).of_notFixed hβ nfx⟩
  · exact ⟨_, _, argNormSteps_prj.2 ⟨_, _, rfl, rfl, .refl⟩,
      splitDev_prjBase b hβ hx (coherent_of_normStep hs₂ cy),
      (ChainCatchesUp.refl (chainTerm_nil ((splitDev_prjBase b hβ hx cy).wf hw))).of_notFixed
        hβ nfx⟩

/-- `NormComm` for an application, from `NormComm` for the function and the argument. -/
lemma normComm_app {β : Lab} {t t' u u' : LTerm} (hβ : β ≠ .T) (h1 : SplitDev sp .tm β t t')
    (h2 : SplitDev sp .tm (argLab t β) u u') (ih1 : NormComm sp .tm β t t')
    (ih2 : NormComm sp .tm (argLab t β) u u') : NormComm sp .tm β (.app t u) (.app t' u') := by
  intro cM hw M' hs
  change NormStepAt _ _ _ at hs
  obtain ⟨ct, cu⟩ := Coherent.app_inv cM
  cases hs with
  | root _ r => exact splitResult_normRule_root hβ cM hw r (.app hβ h1 h2)
  | appL hs₁ =>
    have htD : t ≠ .D := by rintro rfl; exact no_step_D hs₁
    obtain ⟨t'', dt, n, p, k⟩ := ih1 ct hw.2.1 _ hs₁
    have wu' : Wf (argLab t β) u' := h2.wf hw.2.2
    refine splitResult_of_not_fixedHead hβ (not_fixed_app htD) ⟨.app t'' u, .app dt u',
      reflTransGen_map (fun w => .app w u) (fun _ _ h => .appL h) n, .app hβ p (h2.mono ?_),
      chainCatchesUp_app hβ k
        (ChainCatchesUp.refl (chainTerm_nil (wf_mono wu' (h1.argLab_le hβ))))
        h1.coherent.2 p.coherent.2 h2.coherent.2 h2.coherent.2 wu'⟩
    exact LabLe.trans (argLab_le_cStep headSafe_normRule hs₁) (argLab_le_reflTransGen_normStep n)
  | appR hs₂ =>
    obtain ⟨u'', du, n, p, k⟩ := ih2 cu hw.2.2 _ hs₂
    have k' := (k.weaken (LabLe.nil_le _)).mono h2.coherent.2 p.coherent.2 (h1.argLab_le hβ)
    refine ⟨.app t u'', .app t' du,
      reflTransGen_map (fun w => .app t w) (fun _ _ h => .appR h) n, .app hβ h1 p, ?_⟩
    exact (chainCatchesUp_appR hβ h1.coherent.2 (h1.wf hw.2.1) k' p.coherent.2).weaken
      (argLab_app_parSplit hβ h1 u du)

/-- `NormComm` for a pair, from `NormComm` for its components. -/
lemma normComm_pair {β : Lab} {α : List Bool} {a a' b b' : LTerm} (hβ : β ≠ .T)
    (c1 : Conv (erase a) (erase b)) (c2 : Conv (erase a') (erase b'))
    (h1 : SplitDev sp .tm (compLab α false β) a a') (h2 : SplitDev sp .tm (compLab α true β) b b')
    (ih1 : NormComm sp .tm (compLab α false β) a a')
    (ih2 : NormComm sp .tm (compLab α true β) b b') :
    NormComm sp .tm β (.pair α a b) (.pair α a' b') := by
  intro cM hw M' hs
  change NormStepAt _ _ _ at hs
  obtain ⟨_, ca, cb⟩ := cM.pair_inv
  have hpre : Pre α β := hw.1.resolve_left hβ
  cases hs with
  | root _ r => exact splitResult_normRule_root hβ cM hw r (.pair hβ c1 c2 h1 h2)
  | pairL hs₁ =>
    obtain ⟨a'', da, n, p, k⟩ := ih1 ca hw.2.1 _ hs₁
    have cva : Conv (erase a) (erase a'') := conv_reflTransGen_normStep ca (.head hs₁ n)
    have cvd : Conv (erase a') (erase da) := k.toCatchesUp.conv h1.coherent.2 p.coherent.2
    exact splitResult_of_not_fixedHead hβ (by simp [FixedHead]) ⟨.pair α a'' b, .pair α da b',
      reflTransGen_map (fun w => .pair α w b) (fun _ _ h => .pairL h) n,
      .pair hβ (cva.symm.trans c1) (cvd.symm.trans c2) p h2,
      chainCatchesUp_pair hβ k (ChainCatchesUp.refl (chainTerm_nil (h2.wf hw.2.2)))
        (.pair (cvd.symm.trans c2) p.coherent.2 h2.coherent.2) hpre⟩
  | pairR hs₂ =>
    obtain ⟨b'', db, n, p, k⟩ := ih2 cb hw.2.2 _ hs₂
    have cvb : Conv (erase b) (erase b'') := conv_reflTransGen_normStep cb (.head hs₂ n)
    have cvd : Conv (erase b') (erase db) := k.toCatchesUp.conv h2.coherent.2 p.coherent.2
    exact splitResult_of_not_fixedHead hβ (by simp [FixedHead]) ⟨.pair α a b'', .pair α a' db,
      reflTransGen_map (fun w => .pair α a w) (fun _ _ h => .pairR h) n,
      .pair hβ (c1.trans cvb) (c2.trans cvd) h1 p,
      chainCatchesUp_pair hβ (ChainCatchesUp.refl (chainTerm_nil (h1.wf hw.2.1))) k
        (.pair (c2.trans cvd) h1.coherent.2 p.coherent.2) hpre⟩

/-- `NormComm` for a `β`-redex `(λ t) u`, from `NormComm` for the opened bodies and for the
argument. -/
lemma normComm_beta (L : Finset ℕ) {β : Lab} {t t' u u' : LTerm} (hβ : β ≠ .T)
    (hb : ∀ x ∉ L, SplitDev sp .tm β (openTerm t (.fvar x)) (openTerm t' (.fvar x)))
    (hu : SplitDev sp .tm .nil u u')
    (ihb : ∀ x ∉ L, NormComm sp .tm β (openTerm t (.fvar x)) (openTerm t' (.fvar x)))
    (ihu : NormComm sp .tm .nil u u') : NormComm sp .tm β (.app (.abs t) u) (openTerm t' u') := by
  intro cM hw M' hs
  change NormStepAt _ _ _ at hs
  have wM' : Wf β M' := wf_normStep hs hw
  have wd : Wf β (openTerm t' u') := (SplitDev.beta L hβ hb hu).wf hw
  obtain ⟨cf, cu⟩ := Coherent.app_inv cM
  have nfx : ¬ FixedHead (.app (.abs t) u) := by simp [FixedHead]
  cases hs with
  | root _ r => exact splitResult_normRule_root hβ cM hw r (.beta L hβ hb hu)
  | appL hs₁ =>
    cases hs₁ with
    | root _ r =>
      rcases r with (h | h | h) | h
      · cases h
      · cases h
      · cases h with
        | @mk α A B =>
          obtain ⟨n, hm⟩ := parSplit_macro hβ (SplitDev.beta L hβ hb hu)
          rcases hm with ⟨_, _, _, -, p⟩ | ⟨d', p, k⟩
          · exact splitResult_of_not_fixedHead hβ nfx
              ⟨_, _, n, p, ChainCatchesUp.refl (chainTerm_nil wd)⟩
          · exact splitResult_of_not_fixedHead hβ nfx
              ⟨_, d', .refl, p, ChainCatchesUp.of_reflTransGen_normStep k
                  (chainTerm_nil (p.wf wM'))⟩
      · exact splitResult_of_not_fixedHead hβ nfx (etaN_beta_case hβ cM hw hb hu h)
    | abs L₂ _ t₂ hs₂ =>
      obtain ⟨L₃, hL₃⟩ := cf.abs_inv
      fresh z ∉ L ∪ L₂ ∪ L₃ ∪ LTerm.fv t ∪ LTerm.fv t₂ ∪ LTerm.fv t' with
        ⟨zL, zL₂, zL₃, -, zt₂, zt'⟩
      obtain ⟨M'', d', n, p, k⟩ :=
        ihb z zL (hL₃ z zL₃) ((wf_openRec 0 z t β).2 hw.2.1.2) _ (hs₂ z zL₂)
      have l2 : (openTerm t₂ (.fvar z)).lc := normStep_lc (hs₂ z zL₂) (hL₃ z zL₃).lc
      obtain ⟨w, e, L₄, hL₄⟩ := (parSplit_abs_close hβ (fv_closeRec z M'' 0)
        (by rw [openTerm_close p.coherent.1.lc]; exact p)).abs_inv hβ
      simp only [LTerm.abs.injEq] at e
      subst e
      have wu : Wf .nil u := by
        have e : argLab (.abs t) β = .nil := by simp [argLab, hβ]
        have h := hw.2.2; rw [e] at h; exact h
      exact splitResult_of_not_fixedHead hβ nfx
          ⟨.app (.abs (closeRec 0 z M'')) u, openTerm (closeRec 0 z d') u',
          reflTransGen_map (fun w => .app w u) (fun _ _ h => .appL h)
            (reflTransGen_normStep_abs_close zt₂ l2 n),
          .beta L₄ hβ hL₄ hu, chainCatchesUp_openTerm_body zt' hu.coherent.2 (hu.wf wu)
              (hb z zL).coherent.2 p.coherent.2
            (k.weaken (LabLe.nil_le _))⟩
  | appR hs₂ =>
    have e : argLab (.abs t) β = .nil := by simp [argLab, hβ]
    rw [e] at hs₂
    obtain ⟨u'', du, n, p, k⟩ := ihu cu (by have h := hw.2.2; rw [e] at h; exact h) _ hs₂
    exact splitResult_of_not_fixedHead hβ nfx ⟨.app (.abs t) u'', openTerm t' du,
      reflTransGen_map (fun w => .app (.abs t) w) (fun _ _ h => .appR (by rw [e]; exact h)) n,
      .beta L hβ hb p, chainCatchesUp_openTerm_arg (SplitDev.abs L t t' hβ hb).coherent.2
        ((SplitDev.abs L t t' hβ hb).wf hw.2.1) hu.coherent.2 p.coherent.2 k⟩

/-- **A `SplitDev` derivation commutes with an `ArgNormStep` from its source** (`NormComm`), by
induction on `SplitDev`, uniformly in the tag and in `sp`. -/
theorem normComm {m : Tag} {β : Lab} {M d : LTerm}
    (h : SplitDev sp m β M d) : NormComm sp m β M d := by
  induction h with
  | tpos =>
    intro _ _ M' hs; exact absurd rfl (CStep.ne_T (show NormStepAt _ _ M' from hs))
  | fvar x _ =>
    intro _ _ M' hs
    change NormStepAt _ _ _ at hs
    cases hs with
    | root _ r => rcases r with (h | h | h) | h <;> cases h
  | D => intro _ _ M' hs; exact (no_step_D hs).elim
  | F => intro _ _ M' hs; exact (no_step_F hs).elim
  | S => intro _ _ M' hs; exact (no_step_S hs).elim
  | abs L t t' hβ hb ih =>
    intro cM hw M' hs
    change NormStepAt _ _ _ at hs
    cases hs with
    | root _ r => exact splitResult_normRule_root hβ cM hw r (.abs L t t' hβ hb)
    | abs L₂ _ t₂ hs₂ =>
      obtain ⟨L₃, hL₃⟩ := cM.abs_inv
      fresh z ∉ L ∪ L₂ ∪ L₃ ∪ LTerm.fv t ∪ LTerm.fv t₂ ∪ LTerm.fv t' with
        ⟨zL, zL₂, zL₃, -, zt₂, zt'⟩
      obtain ⟨M'', d', n, p, k⟩ :=
        ih z zL (hL₃ z zL₃) ((wf_openRec 0 z t _).2 hw.2) _ (hs₂ z zL₂)
      have l2 : (openTerm t₂ (.fvar z)).lc := normStep_lc (hs₂ z zL₂) (hL₃ z zL₃).lc
      refine splitResult_of_not_fixedHead hβ (by simp [FixedHead]) ⟨.abs (closeRec 0 z M''),
        .abs (closeRec 0 z d'), reflTransGen_normStep_abs_close zt₂ l2 n,
        parSplit_abs_close hβ (fv_closeRec z M'' 0)
            (by rw [openTerm_close p.coherent.1.lc]; exact p),
        chainCatchesUp_abs hβ zt' k (hb z zL).coherent.2 p.coherent.2⟩
  | app hβ h1 h2 ih1 ih2 => exact normComm_app hβ h1 h2 ih1 ih2
  | pair hβ c1 c2 h1 h2 ih1 ih2 => exact normComm_pair hβ c1 c2 h1 h2 ih1 ih2
  | beta L hβ hb hu ihb ihu => exact normComm_beta L hβ hb hu ihb ihu
  | dev hm h ih =>
    intro cM hw M' hs
    obtain ⟨M'', d', n, p, k⟩ := ih cM hw M' (argNormStep_of_dev hm h hs)
    exact ⟨M'', d', n.toNorm, .dev hm p, k⟩
  | fbase hβ hx cy ih => exact normComm_prjBase false hβ hx cy ih
  | @fsplit β γ P₀ P₁ R₀ R₁ sq hβ c h0 h1 ih0 ih1 =>
    exact normComm_split false sq hβ c h0 h1 ih0 ih1
  | sbase hβ cy hx ih => exact normComm_prjBase true hβ hx cy ih
  | @ssplit β γ P₀ P₁ R₀ R₁ sq hβ c h0 h1 ih0 ih1 =>
    exact normComm_split true sq hβ c h0 h1 ih0 ih1
  | @lbase β x x' y hβ hh cy hc hx ih => exact normComm_dbase false hβ hh cy hc ih
  | @lsplit β γ y P₀ P₁ R₀ R₁ sq hβ hh c h0 h1 ih0 ih1 =>
    exact normComm_dsplit false sq hβ hh c h0 h1 ih0 ih1
  | @rbase β x x' y hβ hh cy hc hx ih => exact normComm_dbase true hβ hh cy hc ih
  | @rsplit β γ y P₀ P₁ R₀ R₁ sq hβ hh c h0 h1 ih0 ih1 =>
    exact normComm_dsplit true sq hβ hh c h0 h1 ih0 ih1

/-! ## The path -/

/-- One `NormStepAt .nil` step from the source of `ParSplit sp .nil M d`: `normComm`, with the chain
turned into a `PProjection.BridgeCatchesUp`. -/
theorem parSplit_normStep {M M' d : LTerm} (hw : Wf .nil M) (hs : NormStepAt .nil M M')
    (hp : ParSplit sp .nil M d) :
    ∃ M'' d', ReflTransGen (NormStepAt .nil) M' M'' ∧ ParSplit sp .nil M'' d' ∧
      PProjection.BridgeCatchesUp d d' := by
  obtain ⟨M'', d', n, p, k⟩ := normComm hp hp.coherent.1 hw M' hs
  exact ⟨M'', d', n, p, chainCatchesUp_bridgeCatchesUp k p.coherent.2⟩

/-- **`ParSplit` along `NormStepAt` to the normal form.** For `M` `Wf` at `.nil` and
`ParSplit sp .nil M d`, there are a normal form `c` of `M` and `ParSplit sp .nil c dc` such that
every normal form of `dc` reaches every normal form of `d` by `DupReach`. At `sp := false` this
gives `RProjectionPlus.par_normPath`. -/
theorem parSplit_normPath : ∀ (M : LTerm), Wf .nil M →
    ∀ {d : LTerm}, ParSplit sp .nil M d → ∃ c dc, NormalFormAt .nil M c ∧ ParSplit sp .nil c dc ∧
      ∀ {dN dcN : LTerm}, NormalFormAt .nil d dN → NormalFormAt .nil dc dcN →
        RProjection.DupReach dcN dN := by
  intro M
  induction M using (WellFounded.transGen (normStep_wellFounded .nil)).induction with
  | _ M ih =>
  intro hw d hp
  have cM : Coherent M := hp.coherent.1
  have cd : Coherent d := hp.coherent.2
  by_cases hnf : NormalAt .nil M
  · refine ⟨M, d, ⟨.refl, hnf⟩, hp, fun hdN hdcN => ?_⟩
    exact .of_sim (NormalFormAt.sim_of_coherent (cd) hdcN hdN)
  · simp only [NormalAt, not_not] at hnf
    obtain ⟨M₁, hs⟩ := hnf
    obtain ⟨M'', d', n, p, k⟩ := parSplit_normStep hw hs hp
    have wM'' : Wf .nil M'' := wf_reflTransGen_normStep (.head hs n) hw
    obtain ⟨c, dc, hc, pc, pr⟩ := ih M'' (RProjection.transGen_of hs n) wM'' p
    refine ⟨c, dc, ⟨.head hs (n.trans hc.1), hc.2⟩, pc, fun {dN dcN} hdN hdcN => ?_⟩
    have cd' : Coherent d' := p.coherent.2
    obtain ⟨d'N, hd'N⟩ := exists_normalFormAt .nil d'
    have g : Coherent d'N := (coherent_of_reflTransGen hd'N.1 cd')
    exact RProjection.DupReach.trans g (pr hd'N hdcN)
      (PProjection.dupReach_of_bridgeCatchesUp PProjection.dupStepReach k cd cd' hdN hd'N)

end RProjectionPlus

end SPEta
