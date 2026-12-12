import SPEta.Labelled.Normalization.LocalCoherence

/-!
# Auxiliary lemmas for `normJoin_of_normStep_of_normStep`

`~` is `Sim β` (with parallel form `SimP β`); `ψ` is `erase`.

## Main results

* `LTerm.openTerm_fvar_inj`: opening at a fresh variable is injective;
* `XTree.mono`, `XTree.of_normStep`: `x`-trees survive raising the label and `NormRule` steps
  (`Cancel` inside a tree of pairs);
* `NormRule.mono`, `CStep.lift_or_sim`, `normStep_lift_or_sim`, `normStep_lift`: a step at label
  `ℓ`, seen at a higher label `ℓ'`, is the same step, or, if its position has become transient, a
  `~`-replacement (coherence is what makes `ψ` change only by conversion);
* `SimP.rn_of_normStep`: if renaming `x` to `y` in `a` stays inside `~` (the variable occurs only in
  transient positions, interchangeably), the same holds after a `NormRule` step. This is what the
  critical pair `EtaN` / step inside `M₁` needs: the reduct of `M₁` still has an `x`-free
  representative;
* `normStep_abs_close`, `reflTransGen_normStep_abs_close`, `simP_abs_close`: building steps,
  reductions and `~` under `λ` from one fresh variable.
-/

namespace SPEta

open PreTerm (openTerm closeRec)

set_option autoImplicit false

namespace LabSys

open LabTerm LTerm LabSys LabRename Relation

/-! ## Opening at a fresh variable is injective -/

attribute [local grind =] LTerm.openRec LTerm.fv LabRename.closeRec rn

lemma _root_.SPEta.LabRename.closeRec_openRec_fvar (z : ℕ) (t : LTerm) (k : ℕ)
    (h : z ∉ LTerm.fv t) :
    closeRec k z (LTerm.openRec k (.fvar z) t) = t := by
  induction t generalizing k <;> grind

lemma _root_.SPEta.LabTerm.LTerm.openTerm_fvar_inj {z : ℕ} {s t : LTerm} (hs : z ∉ LTerm.fv s)
    (ht : z ∉ LTerm.fv t)
    (h : openTerm s (.fvar z) = openTerm t (.fvar z)) : s = t := by
  rw [← closeRec_openRec_fvar z s 0 hs, ← closeRec_openRec_fvar z t 0 ht]
  exact congrArg (LabRename.closeRec 0 z) h

/-! ## Building under `λ` from one fresh variable -/

lemma normStep_abs_close {ℓ : Lab} {z : ℕ} {s w : LTerm} (hz : z ∉ LTerm.fv s) (hw : w.lc)
    (h : NormStepAt ℓ (openTerm s (.fvar z)) w) :
    NormStepAt ℓ (.abs s) (.abs (LabRename.closeRec 0 z w)) := by
  refine .abs ∅ _ _ (fun y _ => ?_)
  rw [openRec_closeRec z y hw, ← rn_openTerm_fresh hz]
  exact normStep_rn z y h

lemma reflTransGen_normStep_abs_close {ℓ : Lab} {z : ℕ} {s w : LTerm} (hz : z ∉ LTerm.fv s)
    (hs : (openTerm s (.fvar z)).lc) (h : ReflTransGen (NormStepAt ℓ) (openTerm s (.fvar z)) w) :
    ReflTransGen (NormStepAt ℓ) (.abs s) (.abs (LabRename.closeRec 0 z w)) := by
  have key : ∀ v, ReflTransGen (NormStepAt ℓ) (openTerm s (.fvar z)) v →
      v.lc ∧ ReflTransGen (NormStepAt ℓ) (.abs s) (.abs (LabRename.closeRec 0 z v)) := by
    intro v hv
    induction hv with
    | refl =>
      refine ⟨hs, ?_⟩
      unfold LTerm.openTerm; rw [closeRec_openRec_fvar z s 0 hz]
    | tail _ hst ih =>
      obtain ⟨hl, hr⟩ := ih
      refine ⟨normStep_lc hst hl, hr.tail (.abs ∅ _ _ (fun y _ => ?_))⟩
      rw [openRec_closeRec z y hl, openRec_closeRec z y (normStep_lc hst hl)]
      exact normStep_rn z y hst
  exact (key w h).2

lemma simP_abs_close {ℓ : Lab} (hℓ : ℓ ≠ .T) {z : ℕ} {v w : LTerm} (hv : Coherent v) (hw : w.lc)
    (h : Sim ℓ v w) :
    SimP ℓ (.abs (LabRename.closeRec 0 z v)) (.abs (LabRename.closeRec 0 z w)) := by
  refine .abs ∅ _ _ hℓ (fun y _ => ?_)
  rw [openRec_closeRec z y hv.lc, openRec_closeRec z y hw]
  exact Sim.toSimP (Sim.rn z y h) (coherent_rn z y hv)

lemma _root_.SPEta.LabRename.closeRec_openTerm_fvar {z : ℕ} {s : LTerm} (hz : z ∉ LTerm.fv s) :
    LabRename.closeRec 0 z (openTerm s (.fvar z)) = s := closeRec_openRec_fvar z s 0 hz

/-! ## `x`-trees -/

lemma XTree.mono {x : ℕ} {ℓ ℓ' : Lab} {m : LTerm} (h : XTree x ℓ m) (hle : LabLe ℓ ℓ') :
    XTree x ℓ' m := by
  by_cases hT : ℓ' = .T
  · subst hT; exact .tconv rfl (XTree.lc h) (XTree.conv_erase h)
  induction h generalizing ℓ' with
  | var => exact .var
  | tconv h1 _ _ => subst h1; exact absurd (hle.resolve_right (by simp)) hT
  | pair _ _ ih1 ih2 =>
    exact .pair (ih1 (hle.compLab _ _) (by simp [compLab, hT]))
      (ih2 (hle.compLab _ _) (by simp [compLab, hT]))

lemma XTree.of_normStep {x : ℕ} {ℓ : Lab} {m m' : LTerm} (h : XTree x ℓ m)
    (hs : CStep NormRule ℓ m m') :
    XTree x ℓ m' := by
  induction h generalizing m' with
  | var =>
    cases hs with
    | root _ r => rcases r with (r | r | r) | r <;> cases r
  | tconv h1 _ _ => exact absurd h1 (CStep.ne_T hs)
  | @pair ℓ α a b k1 k2 ih1 ih2 =>
    cases hs with
    | root hβ r =>
      rcases r with (r | r | r) | r
      · cases r with
        | mk i hp =>
          have hle := compLab_le_of_pre hβ hp
          cases i
          · exact XTree.mono k1 hle
          · exact XTree.mono k2 hle
      · cases r
      · cases r
      · cases r
    | pairL h => exact .pair (ih1 h) k2
    | pairR h => exact .pair k1 (ih2 h)

/-! ## Raising the label of a step -/

lemma Sim.mono {ℓ ℓ' : Lab} {t t' : LTerm} (h : Sim ℓ t t') (hle : LabLe ℓ ℓ') : Sim ℓ' t t' := by
  rcases h with rfl | h
  · exact .inl rfl
  · exact .inr (h.mono hle)

lemma NormRule.mono {ℓ ℓ' : Lab} {t t' : LTerm} (h : NormRule ℓ t t') (hle : LabLe ℓ ℓ')
    (hT : ℓ' ≠ .T) : NormRule ℓ' t t' := by
  have hpre : ∀ α, Pre α ℓ → Pre α ℓ' := (hle.resolve_left hT).2
  rcases h with (h | h | h) | h
  · cases h with
    | mk i hp => exact .inl (.inl (.mk i (hpre _ hp)))
  · cases h; exact .inl (.inr (.inl .mk))
  · cases h; exact .inl (.inr (.inr .mk))
  · cases h with
    | mk L hn hx =>
      exact .inr (.mk L hn (fun x hx' => ⟨(hx x hx').1, Sim.mono (hx x hx').2.1 hle,
        XTree.mono (hx x hx').2.2 (hle.argLab _)⟩))

lemma reflGen_map {R S : LTerm → LTerm → Prop} (f : LTerm → LTerm)
    (hf : ∀ a b, R a b → S (f a) (f b))
    {a b : LTerm} (h : ReflGen R a b) : ReflGen S (f a) (f b) := by
  cases h with
  | refl => exact .refl
  | single h => exact .single (hf _ _ h)

lemma coherent_of_reflGen {ℓ : Lab} {a b : LTerm} (h : ReflGen (NormStepAt ℓ) a b)
    (ha : Coherent a) :
    Coherent b := by
  cases h with
  | refl => exact ha
  | single h => exact coherent_of_normStep h ha

/-- **A step seen at a higher label** is the same step, or `~` once its position has become
transient. Generic in the root rule `r`: it needs label monotonicity, closure under renaming, and
that `r`-steps keep `Coherent` and `ψ` up to conversion. -/
theorem _root_.SPEta.LabTerm.CStep.lift_or_sim {r : Lab → LTerm → LTerm → Prop}
    (hmono : ∀ {ℓ ℓ' t t'}, r ℓ t t' → LabLe ℓ ℓ' → ℓ' ≠ .T → r ℓ' t t')
    (hrn : ∀ z y β t t', r β t t' → r β (rn z y t) (rn z y t'))
    (hcoh : ∀ {β t t'}, CStep r β t t' → Coherent t → Coherent t')
    (hconv : ∀ {β t t'}, CStep r β t t' → Coherent t → Conv (erase t) (erase t'))
    {ℓ ℓ' : Lab} {t t' : LTerm} (h : CStep r ℓ t t') (hc : Coherent t) (hle : LabLe ℓ ℓ') :
    CStep r ℓ' t t' ∨ Sim ℓ' t t' := by
  have top : ∀ {β t t'}, CStep r β t t' → Coherent t → Sim .T t t' :=
    fun h hc => .inr (.tpos hc (hcoh h hc) (hconv h hc))
  by_cases hT : ℓ' = .T
  · subst hT; exact .inr (top h hc)
  induction h generalizing ℓ' with
  | root _ r => exact .inl (.root hT (hmono r hle hT))
  | @abs L ℓ t t₁ hs ih =>
    obtain ⟨L', hL'⟩ := hc.abs_inv
    fresh z ∉ L ∪ L' ∪ LTerm.fv t ∪ LTerm.fv t₁ with ⟨zL, zL', zt, zt₁⟩
    have co := hL' z zL'
    have hw := (hcoh (hs z zL) co).lc
    rcases ih z zL co hle hT with st | sm
    · have := cStep_abs_close hrn zt hw st
      rw [closeRec_openTerm_fvar zt₁] at this
      exact .inl this
    · have := simP_abs_close hT (z := z) co hw sm
      rw [closeRec_openTerm_fvar zt, closeRec_openTerm_fvar zt₁] at this
      exact .inr (.inr this)
  | @appL ℓ t t₁ u h₀ ih =>
    obtain ⟨c1, c2⟩ := hc.app_inv
    rcases ih c1 hle hT with st | e | sp
    · exact .inl (.appL st)
    · exact .inr (.inl (by rw [e]))
    · exact .inr (.inr (.app hT sp (SimP.refl c2 _)))
  | @appR ℓ t u u₁ h₀ ih =>
    obtain ⟨c1, c2⟩ := hc.app_inv
    have key : Sim (argLab t ℓ') u u₁ → Sim ℓ' (.app t u) (.app t u₁) := by
      rintro (e | sp)
      · exact .inl (by rw [e])
      · exact .inr (.app hT (SimP.refl c1 _) sp)
    by_cases hA : argLab t ℓ' = .T
    · exact .inr (key (by rw [hA]; exact top h₀ c2))
    rcases ih c2 (hle.argLab t) hA with st | sm
    · exact .inl (.appR st)
    · exact .inr (key sm)
  | @pairL ℓ α a a₁ b h₀ ih =>
    obtain ⟨_, c1, c2⟩ := hc.pair_inv
    rcases ih c1 (hle.compLab α false) (compLab_ne_T_of_ne_T hT α false) with st | sm
    · exact .inl (.pairL st)
    · exact .inr (.inr (simP_pair hT hc (hcoh (.pairL h₀) hc)
        (Sim.toSimP sm c1) (SimP.refl c2 _)))
  | @pairR ℓ α a b b₁ h₀ ih =>
    obtain ⟨_, c1, c2⟩ := hc.pair_inv
    rcases ih c2 (hle.compLab α true) (compLab_ne_T_of_ne_T hT α true) with st | sm
    · exact .inl (.pairR st)
    · exact .inr (.inr (simP_pair hT hc (hcoh (.pairR h₀) hc)
        (SimP.refl c1 _) (Sim.toSimP sm c2)))

/-- **A step at `ℓ` is, at `ℓ' ≥ ℓ`, the same step or `~`** (`CStep.lift_or_sim` for `NormRule`). -/
theorem normStep_lift_or_sim {ℓ ℓ' : Lab} {t t' : LTerm} (h : NormStepAt ℓ t t') (hc : Coherent t)
    (hle : LabLe ℓ ℓ') : NormStepAt ℓ' t t' ∨ Sim ℓ' t t' :=
  CStep.lift_or_sim (r := NormRule) (fun r hle hT => NormRule.mono r hle hT)
      (fun z y _ _ _ h => normRule_rn z y h)
    coherent_of_normStep conv_erase_of_normStep h hc hle

/-- `normStep_lift_or_sim` as at most one step followed by `~`. -/
theorem normStep_lift {ℓ ℓ' : Lab} {t t' : LTerm} (h : CStep NormRule ℓ t t') (hc : Coherent t)
    (hle : LabLe ℓ ℓ') : ∃ u, ReflGen (NormStepAt ℓ') t u ∧ Sim ℓ' u t' := by
  rcases normStep_lift_or_sim h hc hle with st | sm
  exacts [⟨t', .single st, .inl rfl⟩, ⟨t, .refl, sm⟩]

/-! ## Swapping a variable that occurs only in transient positions -/

/-- If renaming `x` to `y` in `a` stays inside `~`, the same holds after a `NormRule` step in
context. -/
theorem SimP.rn_of_normStep {x y : ℕ} {β : Lab} {a b : LTerm} (h : CStep NormRule β a b)
    (hs : SimP β a (rn x y a)) : SimP β b (rn x y b) := by
  induction h with
  | @root β t t' hβ r =>
    rcases r with (r | r | r) | r
    · cases r with
      | @mk α a₀ a₁ i hp =>
        simp only [rn] at hs
        obtain ⟨k0, k1⟩ := SimP.pair_inv hs hβ
        have hle := compLab_le_of_pre hβ hp
        cases i
        · exact k0.mono hle
        · exact k1.mono hle
    · cases r with
      | @mk α a₀ a₁ r =>
        have hb := coherent_of_normStep (.root hβ (.inl (.inr (.inl .mk))) :
          NormStepAt β (.app (.pair α a₀ a₁) r) _) hs.coherent.1
        have hb' := coherent_rn x y hb
        simp only [rn] at hs hb' ⊢
        obtain ⟨kp, kr⟩ := SimP.app_inv hs hβ
        obtain ⟨k0, k1⟩ := SimP.pair_inv kp hβ
        rw [argLab_pair_of_ne_T _ _ _ hβ] at kr
        exact simP_pair hβ hb hb'
          (.app (compLab_ne_T_of_ne_T hβ _ _) k0 (kr.mono (LabLe.nil_le _)))
          (.app (compLab_ne_T_of_ne_T hβ _ _) k1 (kr.mono (LabLe.nil_le _)))
    · cases r with
      | @mk α p q =>
        have hb := coherent_of_normStep (.root hβ (.inl (.inr (.inr .mk))) :
          NormStepAt β (.abs (.pair α p q)) _) hs.coherent.1
        have hb' := coherent_rn x y hb
        simp only [rn] at hs hb' ⊢
        cases hs with
        | tpos => exact absurd rfl hβ
        | abs L _ _ _ kb =>
          have kb' := fun w hw => SimP.pair_inv (kb w hw) hβ
          exact simP_pair hβ hb hb'
            (.abs L _ _ (compLab_ne_T_of_ne_T hβ _ _) (fun w hw => (kb' w hw).1))
            (.abs L _ _ (compLab_ne_T_of_ne_T hβ _ _) (fun w hw => (kb' w hw).2))
    · cases r with
      | mk L hn hx =>
        rename_i m₁ m₂
        simp only [rn] at hs
        cases hs with
        | tpos => exact absurd rfl hβ
        | abs L' _ _ _ kb =>
          obtain ⟨w, hw⟩ := exists_notMem_finset (L ∪ L' ∪ {x})
          simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hw
          have k := (SimP.app_inv (kb w hw.1.2) hβ).1
          obtain ⟨_, h2, _⟩ := hx w hw.1.1
          have e2 :=
            Sim.toSimP h2 (SimP.app_inv (kb w hw.1.2) hβ).1.coherent.1
          change SimP β (openTerm m₁ (.fvar w)) (openTerm (rn x y m₁) (.fvar w)) at k
          rw [← rn_openTerm hw.2] at k
          exact e2.symm.trans (k.trans (SimP.rn x y e2))
  | @abs L β t t' hst ih =>
    have hβ := CStep.ne_T (CStep.abs L t t' hst)
    simp only [rn] at hs ⊢
    cases hs with
    | tpos => exact absurd rfl hβ
    | abs L' _ _ _ kb =>
      refine .abs (L ∪ L' ∪ {x}) _ _ hβ (fun w hw => ?_)
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hw
      rw [← rn_openTerm hw.2]
      have k := kb w hw.1.2
      rw [← rn_openTerm hw.2] at k
      exact ih w hw.1.1 k
  | @appL β t t' u h₀ ih =>
    have hβ := CStep.ne_T h₀
    simp only [rn] at hs ⊢
    obtain ⟨k1, k2⟩ := SimP.app_inv hs hβ
    exact .app hβ (ih k1) (k2.mono (argLab_le_cStep headSafe_normRule h₀))
  | @appR β t u u' h₀ ih =>
    have hβ : β ≠ .T := by intro e; subst e; exact CStep.ne_T h₀ (argLab_T t)
    simp only [rn] at hs ⊢
    obtain ⟨k1, k2⟩ := SimP.app_inv hs hβ
    exact .app hβ k1 (ih k2)
  | @pairL β α a a' b h₀ ih | @pairR β α a b b' h₀ ih =>
    have hβ : β ≠ .T := by intro e; subst e; exact CStep.ne_T h₀ (by simp [compLab])
    have hb := coherent_of_normStep (by first | exact CStep.pairL h₀ | exact CStep.pairR h₀)
      hs.coherent.1
    have hb' := coherent_rn x y hb
    simp only [rn] at hs hb' ⊢
    obtain ⟨k1, k2⟩ := SimP.pair_inv hs hβ
    first | exact simP_pair hβ hb hb' (ih k1) k2 | exact simP_pair hβ hb hb' k1 (ih k2)

end LabSys

end SPEta
