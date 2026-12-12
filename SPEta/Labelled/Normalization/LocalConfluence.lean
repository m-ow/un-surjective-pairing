import SPEta.Labelled.Normalization.LocalConfluenceAux

/-!
# Local confluence and confluence of `NormStepAt` modulo `~`

`~` is `Sim β` (with parallel form `SimP β`), and `NormJoin β b c` says that `b` and `c` have
`NormStepAt β`-reducts related by `~`. On `Coherent` terms (locally closed, coherent pairs
everywhere), two `NormStepAt β` steps from the same term have `NormJoin` reducts.

## Main results

* `NormRule.normJoin`: a root step against any step, one lemma per root rule (`Cancel.normJoin`,
  `AppDist.normJoin`, `AbsDist.normJoin`, `EtaN.normJoin`): the overlaps `Cancel`/`Cancel`,
  `AppDist`/`Cancel`, `AbsDist`/`Cancel`, `EtaN`/`AppDist`, `EtaN`/`EtaN`, and the non-overlapping
  cases (step in a component, in the argument of `AppDist` (copied twice, at higher labels), in `M₁`
  or `M₂` of `EtaN`);
* `normJoin_of_normStep_of_normStep`: local confluence of `NormStepAt β` modulo `~`;
* `normStep_confluent_modulo`, `NormalFormAt.sim_of_coherent`: on `Coherent` terms, `NormStepAt β`
  is confluent modulo `~`, and `NormalFormAt β` normal forms are unique modulo `~`.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace LabSys

open LabTerm LTerm LabSys LabRename Relation

/-- `b` and `c` have `NormStepAt β`-reducts related by `~`. -/
abbrev NormJoin (β : Lab) (b c : LTerm) : Prop := Rewriting.JoinModulo (NormStepAt β) (Sim β) b c

lemma NormJoin.refl {β : Lab} (b : LTerm) : NormJoin β b b := ⟨b, b, .refl, .refl, .inl rfl⟩

lemma NormJoin.symm {β : Lab} {b c : LTerm} (h : NormJoin β b c) : NormJoin β c b := by
  obtain ⟨d, e, hd, he, s⟩ := h
  exact ⟨e, d, he, hd, (Sim.equivalence β).symm s⟩

lemma reflTransGen_of_reflGen_normStep {ℓ : Lab} {a b : LTerm}
    (h : ReflGen (NormStepAt ℓ) a b) : ReflTransGen (NormStepAt ℓ) a b := by
  cases h with
  | refl => exact .refl
  | single h => exact .single h

/-- `reflTransGen_lift` for labelled terms (fixes the carrier for elaboration). -/
lemma reflTransGen_map {R S : LTerm → LTerm → Prop} (f : LTerm → LTerm)
    (hf : ∀ a b, R a b → S (f a) (f b)) {a b : LTerm} (h : ReflTransGen R a b) :
    ReflTransGen S (f a) (f b) :=
  reflTransGen_lift f hf h

lemma normStep_cancel_left {β : Lab} (hβ : β ≠ .T) {α : List Bool} {a₀ a₁ : LTerm}
    (hp : Pre (α ++ [false]) β) :
    NormStepAt β (.pair α a₀ a₁) a₀ := .root hβ (.inl (.inl (.mk false hp)))

lemma normStep_cancel_right {β : Lab} (hβ : β ≠ .T) {α : List Bool} {a₀ a₁ : LTerm}
    (hp : Pre (α ++ [true]) β) :
    NormStepAt β (.pair α a₀ a₁) a₁ := .root hβ (.inl (.inl (.mk true hp)))

lemma _root_.SPEta.LabTerm.not_pre_snoc_false_and_true {α : List Bool} {β : Lab}
    (h0 : Pre (α ++ [false]) β) (h1 : Pre (α ++ [true]) β) :
    False := by
  have key : ∀ w : List Bool, α ++ [false] <+: w → α ++ [true] <+: w → False := by
    intro w p0 p1
    have h := List.prefix_of_prefix_length_le p0 p1 (by simp)
    have e := List.IsPrefix.eq_of_length h (by simp)
    simp at e
  cases β with
  | fin w => exact key w h0 h1
  | T => exact h0

lemma Sim.pair_inv {β : Lab} (hβ : β ≠ .T) {α : List Bool} {A B C E : LTerm}
    (h : Sim β (.pair α A B) (.pair α C E)) :
    Sim (compLab α false β) A C ∧ Sim (compLab α true β) B E := by
  rcases h with h | h
  · simp only [LTerm.pair.injEq] at h
    exact ⟨.inl h.2.1, .inl h.2.2⟩
  · obtain ⟨k1, k2⟩ := SimP.pair_inv h hβ
    exact ⟨.inr k1, .inr k2⟩

lemma Sim.exists_eq_pair {β : Lab} (hβ : β ≠ .T) {α : List Bool} {A B n : LTerm}
    (h : Sim β (.pair α A B) n) : ∃ n₀ n₁, n = .pair α n₀ n₁ := by
  rcases h with rfl | h
  · exact ⟨A, B, rfl⟩
  · cases h with
    | tpos => exact absurd rfl hβ
    | pair => exact ⟨_, _, rfl⟩

attribute [local grind =] LTerm.openRec LTerm.fv LabRename.closeRec rn

lemma _root_.SPEta.LabTerm.LTerm.notMem_fv_openRec_fvar (z : ℕ) (t : LTerm) (k x : ℕ)
    (h : x ∉ LTerm.fv t) (hxz : x ≠ z) :
    x ∉ LTerm.fv (LTerm.openRec k (.fvar z) t) := by
  induction t generalizing k <;> grind

lemma _root_.SPEta.LabTerm.LTerm.lc_openTerm_fvar {s : LTerm} (h : (LTerm.abs s).lc) (z : ℕ) :
    (openTerm s (.fvar z)).lc := by
  obtain ⟨L, hL⟩ := lc_abs_inv h
  obtain ⟨w, hw⟩ := exists_notMem_finset (L ∪ LTerm.fv s)
  simp only [Finset.mem_union, not_or] at hw
  have := rn_lc w z (hL w hw.1)
  rwa [rn_openTerm_fresh hw.2] at this

/-! ## Joins through contexts -/

lemma NormJoin.app_left {β : Lab} (hβ : β ≠ .T) {t₁ t₂ u : LTerm} (h1 : Coherent t₁)
    (hu : Coherent u) (h : NormJoin β t₁ t₂) : NormJoin β (.app t₁ u) (.app t₂ u) := by
  obtain ⟨d, e, hd, he, s⟩ := h
  refine ⟨.app d u, .app e u, reflTransGen_map (fun w => .app w u) (fun _ _ h => .appL h) hd,
    reflTransGen_map (fun w => .app w u) (fun _ _ h => .appL h) he,
    .inr (.app hβ ?_ (SimP.refl hu _))⟩
  exact Sim.toSimP s (coherent_of_reflTransGen hd h1)

lemma NormJoin.app_right {β : Lab} (hβ : β ≠ .T) {t u₁ u₂ : LTerm} (ht : Coherent t)
    (h1 : Coherent u₁) (h : NormJoin (argLab t β) u₁ u₂) : NormJoin β (.app t u₁) (.app t u₂) := by
  obtain ⟨d, e, hd, he, s⟩ := h
  refine ⟨.app t d, .app t e, reflTransGen_map (fun w => .app t w) (fun _ _ h => .appR h) hd,
    reflTransGen_map (fun w => .app t w) (fun _ _ h => .appR h) he,
    .inr (.app hβ (SimP.refl ht _) ?_)⟩
  exact Sim.toSimP s (coherent_of_reflTransGen hd h1)

lemma NormJoin.pair_left {β : Lab} (hβ : β ≠ .T) {α : List Bool} {a₁ a₂ b : LTerm}
    (h1 : Coherent (.pair α a₁ b)) (h2 : Coherent (.pair α a₂ b))
    (h : NormJoin (compLab α false β) a₁ a₂) : NormJoin β (.pair α a₁ b) (.pair α a₂ b) := by
  obtain ⟨d, e, hd, he, s⟩ := h
  have hd' : ReflTransGen (NormStepAt β) (.pair α a₁ b) (.pair α d b) :=
    reflTransGen_map (fun w => .pair α w b) (fun _ _ h => .pairL h) hd
  have he' : ReflTransGen (NormStepAt β) (.pair α a₂ b) (.pair α e b) :=
    reflTransGen_map (fun w => .pair α w b) (fun _ _ h => .pairL h) he
  refine ⟨_, _, hd', he', .inr (simP_pair hβ (coherent_of_reflTransGen hd' h1)
    (coherent_of_reflTransGen he' h2) ?_ (SimP.refl h1.pair_inv.2.2 _))⟩
  exact Sim.toSimP s (coherent_of_reflTransGen hd h1.pair_inv.2.1)

lemma NormJoin.pair_right {β : Lab} (hβ : β ≠ .T) {α : List Bool} {a b₁ b₂ : LTerm}
    (h1 : Coherent (.pair α a b₁)) (h2 : Coherent (.pair α a b₂))
    (h : NormJoin (compLab α true β) b₁ b₂) : NormJoin β (.pair α a b₁) (.pair α a b₂) := by
  obtain ⟨d, e, hd, he, s⟩ := h
  have hd' : ReflTransGen (NormStepAt β) (.pair α a b₁) (.pair α a d) :=
    reflTransGen_map (fun w => .pair α a w) (fun _ _ h => .pairR h) hd
  have he' : ReflTransGen (NormStepAt β) (.pair α a b₂) (.pair α a e) :=
    reflTransGen_map (fun w => .pair α a w) (fun _ _ h => .pairR h) he
  refine ⟨_, _, hd', he', .inr (simP_pair hβ (coherent_of_reflTransGen hd' h1)
    (coherent_of_reflTransGen he' h2) (SimP.refl h1.pair_inv.2.1 _) ?_)⟩
  exact Sim.toSimP s (coherent_of_reflTransGen hd h1.pair_inv.2.2)

lemma NormJoin.abs {β : Lab} (hβ : β ≠ .T) {s₁ s₂ : LTerm} {z : ℕ} (hz1 : z ∉ LTerm.fv s₁)
    (hz2 : z ∉ LTerm.fv s₂) (h1 : Coherent (openTerm s₁ (.fvar z)))
    (h2 : Coherent (openTerm s₂ (.fvar z)))
    (h : NormJoin β (openTerm s₁ (.fvar z)) (openTerm s₂ (.fvar z))) :
    NormJoin β (.abs s₁) (.abs s₂) := by
  obtain ⟨d, e, hd, he, s⟩ := h
  exact ⟨_, _, reflTransGen_normStep_abs_close hz1 h1.lc hd,
      reflTransGen_normStep_abs_close hz2 h2.lc he,
    .inr (simP_abs_close hβ (coherent_of_reflTransGen hd h1) (coherent_of_reflTransGen he h2).lc s)⟩

/-! ## A root step against any step -/

/-- `Cancel` at the root against any step: `Cancel`/`Cancel` (same redex, or excluded by
`not_pre_snoc_false_and_true`); a step in the kept component lifts to the root label; in the erased
one it is lost. -/
lemma _root_.SPEta.LabTerm.Cancel.normJoin {β : Lab} (hβ : β ≠ .T) {a b c : LTerm}
    (r : Cancel β a b)
    (h2 : CStep NormRule β a c) (ha : Coherent a) : NormJoin β b c := by
  cases r with
  | @mk α a₀ a₁ i hp =>
    obtain ⟨_, k0, k1⟩ := ha.pair_inv
    cases h2 with
    | root _ r2 =>
      rcases r2 with (r2 | r2 | r2) | r2
      · cases r2 with
        | mk j hp' =>
          by_cases hij : i = j
          · subst hij; exact NormJoin.refl _
          · exfalso
            cases i <;> cases j
            · exact hij rfl
            · exact not_pre_snoc_false_and_true hp hp'
            · exact not_pre_snoc_false_and_true hp' hp
            · exact hij rfl
      · cases r2
      · cases r2
      · cases r2
    | @pairL _ _ _ a₀' _ h =>
      cases i
      · obtain ⟨u, hu, hs⟩ := normStep_lift h k0 (compLab_le_of_pre hβ hp)
        exact ⟨u, a₀', reflTransGen_of_reflGen_normStep hu, .single
            (normStep_cancel_left hβ hp), hs⟩
      · exact ⟨a₁, a₁, .refl, .single (normStep_cancel_right hβ hp), .inl rfl⟩
    | @pairR _ _ _ _ a₁' h =>
      cases i
      · exact ⟨a₀, a₀, .refl, .single (normStep_cancel_left hβ hp), .inl rfl⟩
      · obtain ⟨u, hu, hs⟩ := normStep_lift h k1 (compLab_le_of_pre hβ hp)
        exact ⟨u, a₁', reflTransGen_of_reflGen_normStep hu, .single
            (normStep_cancel_right hβ hp), hs⟩

/-- `AppDist` at the root against any step: `AppDist`/`Cancel` (one `Cancel` on each side); steps in
the components commute; a step in the argument is copied twice, at higher labels (`normStep_lift`),
closing modulo `~`. -/
lemma _root_.SPEta.LabTerm.AppDist.normJoin {β : Lab} (hβ : β ≠ .T) {a b c : LTerm}
    (r : AppDist β a b)
    (h2 : CStep NormRule β a c) (ha : Coherent a) : NormJoin β b c := by
  cases r with
  | @mk α a₀ a₁ r₀ =>
    obtain ⟨kp, kr⟩ := ha.app_inv
    obtain ⟨_, k0, k1⟩ := kp.pair_inv
    have hc0 := compLab_ne_T_of_ne_T hβ α false
    have hc1 := compLab_ne_T_of_ne_T hβ α true
    cases h2 with
    | root _ r2 =>
      rcases r2 with (r2 | r2 | r2) | r2
      · cases r2
      · cases r2; exact NormJoin.refl _
      · cases r2
      · cases r2
    | appL h =>
      cases h with
      | root _ r3 =>
        rcases r3 with (r3 | r3 | r3) | r3
        · cases r3 with
          | mk j hp =>
            cases j
            · exact ⟨_, _, .single (normStep_cancel_left hβ hp), .refl, .inl rfl⟩
            · exact ⟨_, _, .single (normStep_cancel_right hβ hp), .refl, .inl rfl⟩
        · cases r3
        · cases r3
        · cases r3
      | pairL h' =>
        exact ⟨_, _, .single (.pairL (.appL h')), .single (.root hβ (.inl (.inr (.inl .mk)))),
          .inl rfl⟩
      | pairR h' =>
        exact ⟨_, _, .single (.pairR (.appL h')), .single (.root hβ (.inl (.inr (.inl .mk)))),
          .inl rfl⟩
    | @appR _ _ _ r' h =>
      have hc' := coherent_of_normStep (CStep.appR h) ha
      rw [argLab_pair_of_ne_T _ _ _ hβ] at h
      obtain ⟨u₀, hu₀, s₀⟩ := normStep_lift h kr (LabLe.nil_le (argLab a₀ (compLab α false β)))
      obtain ⟨u₁, hu₁, s₁⟩ := normStep_lift h kr (LabLe.nil_le (argLab a₁ (compLab α true β)))
      have l₀ := coherent_of_reflGen hu₀ kr
      have l₁ := coherent_of_reflGen hu₁ kr
      have chain : ReflTransGen (NormStepAt β) (.pair α (.app a₀ r₀) (.app a₁ r₀))
          (.pair α (.app a₀ u₀) (.app a₁ u₁)) :=
        (reflTransGen_of_reflGen_normStep (reflGen_map (fun w => .pair α (.app a₀ w) (.app a₁ r₀))
          (fun _ _ h => .pairL (.appR h)) hu₀)).trans
        (reflTransGen_of_reflGen_normStep (reflGen_map (fun w => .pair α (.app a₀ u₀) (.app a₁ w))
          (fun _ _ h => .pairR (.appR h)) hu₁))
      have hP := coherent_of_reflTransGen chain
          (coherent_of_normStep (.root hβ (.inl (.inr (.inl .mk)))) ha)
      have hQ : Coherent (.pair α (.app a₀ r') (.app a₁ r')) :=
        coherent_of_normStep (.root hβ (.inl (.inr (.inl .mk)))) hc'
      refine ⟨.pair α (.app a₀ u₀) (.app a₁ u₁), _, chain,
        .single (.root hβ (.inl (.inr (.inl .mk)))), .inr ?_⟩
      exact simP_pair hβ hP hQ (.app hc0 (SimP.refl k0 _) (Sim.toSimP s₀ l₀))
        (.app hc1 (SimP.refl k1 _) (Sim.toSimP s₁ l₁))

/-- `AbsDist` at the root against any step: `AbsDist`/`Cancel` (exact), or a step in a component of
the body, closed under the binder (`normStep_abs_close`). -/
lemma _root_.SPEta.LabTerm.AbsDist.normJoin {β : Lab} (hβ : β ≠ .T) {a b c : LTerm}
    (r : AbsDist β a b)
    (h2 : CStep NormRule β a c) (ha : Coherent a) : NormJoin β b c := by
  cases r with
  | @mk α x y =>
    cases h2 with
    | root _ r2 =>
      rcases r2 with (r2 | r2 | r2) | r2
      · cases r2
      · cases r2
      · cases r2; exact NormJoin.refl _
      · cases r2
    | abs L _ s' hs =>
      obtain ⟨z, hz⟩ := exists_notMem_finset (L ∪ LTerm.fv x ∪ LTerm.fv y ∪ LTerm.fv s')
      simp only [Finset.mem_union, not_or] at hz
      have k := hs z hz.1.1.1
      change CStep NormRule β (.pair α (LTerm.openRec 0 (.fvar z) x) (LTerm.openRec 0 (.fvar z) y))
        (LTerm.openRec 0 (.fvar z) s') at k
      generalize hq : LTerm.openRec 0 (.fvar z) s' = q at k
      cases k with
      | root _ r3 =>
        rcases r3 with (r3 | r3 | r3) | r3
        · cases r3 with
          | mk i hp =>
            cases i
            · have e : s' = x := LTerm.openTerm_fvar_inj hz.2 hz.1.1.2
                (by unfold LTerm.openTerm; simpa using hq)
              subst e
              exact ⟨_, _, .single (normStep_cancel_left hβ hp), .refl, .inl rfl⟩
            · have e : s' = y := LTerm.openTerm_fvar_inj hz.2 hz.1.2
                (by unfold LTerm.openTerm; simpa using hq)
              subst e
              exact ⟨_, _, .single (normStep_cancel_right hβ hp), .refl, .inl rfl⟩
        · cases r3
        · cases r3
        · cases r3
      | @pairL _ _ _ x' _ h' =>
        obtain ⟨s₀, s₁, rfl⟩ := openRec_fvar_eq_pair hq
        simp only [LTerm.openRec, LTerm.pair.injEq] at hq
        simp only [LTerm.fv, Finset.mem_union, not_or] at hz
        have e : s₁ = y := LTerm.openTerm_fvar_inj hz.2.2 hz.1.2 hq.2.2
        subst e
        rw [← hq.2.1] at h'
        have hl := normStep_lc h' (lc_pair_inv (LTerm.lc_openTerm_fvar ha.lc z)).1
        have st := normStep_abs_close hz.1.1.2 hl h'
        rw [show LabRename.closeRec 0 z (LTerm.openRec 0 (.fvar z) s₀) = s₀ from
          closeRec_openRec_fvar z s₀ 0 hz.2.1] at st
        exact ⟨_, _, .single (.pairL st), .single (.root hβ (.inl (.inr (.inr .mk)))), .inl rfl⟩
      | @pairR _ _ _ _ y' h' =>
        obtain ⟨s₀, s₁, rfl⟩ := openRec_fvar_eq_pair hq
        simp only [LTerm.openRec, LTerm.pair.injEq] at hq
        simp only [LTerm.fv, Finset.mem_union, not_or] at hz
        have e : s₀ = x := LTerm.openTerm_fvar_inj hz.2.1 hz.1.1.2 hq.2.1
        subst e
        rw [← hq.2.2] at h'
        have hl := normStep_lc h' (lc_pair_inv (LTerm.lc_openTerm_fvar ha.lc z)).2
        have st := normStep_abs_close hz.1.2 hl h'
        rw [show LabRename.closeRec 0 z (LTerm.openRec 0 (.fvar z) s₁) = s₁ from
          closeRec_openRec_fvar z s₁ 0 hz.2.2] at st
        exact ⟨_, _, .single (.pairR st), .single (.root hβ (.inl (.inr (.inr .mk)))), .inl rfl⟩

/-- `EtaN` from `λ([p₀, p₁]_α m₂)` to `n`, against `AppDist` under the binder: the distributed
term `λ[p₀ m₂, p₁ m₂]_α` reaches `n` by `AbsDist`, then `EtaN` in each component. -/
lemma etaN_appDist_normJoin {β : Lab} (hβ : β ≠ .T) (L : Finset ℕ) {α : List Bool}
    {p₀ p₁ m₂ n : LTerm} (hn : n.lc)
    (hx : ∀ x ∉ L, x ∉ LTerm.fv n ∧ Sim β (openTerm (.pair α p₀ p₁) (.fvar x)) n ∧
      XTree x (argLab (openTerm (.pair α p₀ p₁) (.fvar x)) β) (openTerm m₂ (.fvar x)))
    {z : ℕ} (hzL : z ∉ L) : NormJoin β n (.abs (.pair α (.app p₀ m₂) (.app p₁ m₂))) := by
  obtain ⟨n₀, n₁, rfl⟩ := Sim.exists_eq_pair hβ (hx z hzL).2.1
  have hc0 := compLab_ne_T_of_ne_T hβ α false
  have hc1 := compLab_ne_T_of_ne_T hβ α true
  obtain ⟨hn₀, hn₁⟩ := lc_pair_inv hn
  have comp : ∀ w ∉ L, (w ∉ LTerm.fv n₀ ∧ w ∉ LTerm.fv n₁) ∧
      Sim (compLab α false β) (openTerm p₀ (.fvar w)) n₀ ∧
      Sim (compLab α true β) (openTerm p₁ (.fvar w)) n₁ ∧
      XTree w .nil (openTerm m₂ (.fvar w)) := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hx w hw
    simp only [LTerm.fv, Finset.mem_union, not_or] at h1
    obtain ⟨e0, e1⟩ := Sim.pair_inv hβ h2
    refine ⟨h1, e0, e1, ?_⟩
    have : argLab (openTerm (.pair α p₀ p₁) (.fvar w)) β = .nil :=
      argLab_pair_of_ne_T _ _ _ hβ
    rw [this] at h3; exact h3
  have η0 : NormStepAt (compLab α false β) (.abs (.app p₀ m₂)) n₀ :=
    .root hc0 (.inr (.mk L hn₀ (fun w hw => ⟨(comp w hw).1.1, (comp w hw).2.1,
      XTree.mono (comp w hw).2.2.2 (LabLe.nil_le _)⟩)))
  have η1 : NormStepAt (compLab α true β) (.abs (.app p₁ m₂)) n₁ :=
    .root hc1 (.inr (.mk L hn₁ (fun w hw => ⟨(comp w hw).1.2, (comp w hw).2.2.1,
      XTree.mono (comp w hw).2.2.2 (LabLe.nil_le _)⟩)))
  exact ⟨_, _, .refl,
    ((ReflTransGen.single (.root hβ (.inl (.inr (.inr .mk))))).tail (.pairL η0)).tail
      (.pairR η1), .inl rfl⟩

/-- `EtaN` from `λ(m₁ m₂)` to `n`, against a step `m₁ → s₁` under the binder: `n` steps along
(`simNormComm`), and `λ(s₁ m₂)` is still an `EtaN` redex. -/
lemma etaN_appL_normJoin {β : Lab} (hβ : β ≠ .T) (L : Finset ℕ) {m₁ m₂ s₁ n : LTerm}
    (hn : n.lc)
    (hx : ∀ x ∉ L, x ∉ LTerm.fv n ∧ Sim β (openTerm m₁ (.fvar x)) n ∧
      XTree x (argLab (openTerm m₁ (.fvar x)) β) (openTerm m₂ (.fvar x)))
    {z : ℕ} (hzL : z ∉ L) (hzm₁ : z ∉ LTerm.fv m₁) (hzs : z ∉ LTerm.fv s₁)
    (hm1z : Coherent (LTerm.openRec 0 (.fvar z) m₁))
    (h' : CStep NormRule β (LTerm.openRec 0 (.fvar z) m₁) (LTerm.openRec 0 (.fvar z) s₁)) :
    NormJoin β n (.abs (.app s₁ m₂)) := by
  obtain ⟨n'', hn'', hs''⟩ := simNormComm β _ _ _ (hx z hzL).2.1 h'
  have hlc'' := normStep_lc hn'' hn
  refine ⟨n'', n'', .single hn'', .single (.root hβ (.inr (.mk
    (L ∪ {z} ∪ LTerm.fv n'') hlc'' (fun x hx' => ?_)))), .inl rfl⟩
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx'
  obtain ⟨⟨hxL, -⟩, hxn⟩ := hx'
  obtain ⟨_, h2, h3⟩ := hx x hxL
  have e1 : rn z x (LTerm.openRec 0 (.fvar z) m₁) = openTerm m₁ (.fvar x) :=
    rn_openTerm_fresh hzm₁
  have e2 : rn z x (LTerm.openRec 0 (.fvar z) s₁) = openTerm s₁ (.fvar x) :=
    rn_openTerm_fresh hzs
  -- `m₁` at `z` and at `x` are `~`-related (both `~ n`)
  have sw : SimP β (LTerm.openRec 0 (.fvar z) m₁)
      (rn z x (LTerm.openRec 0 (.fvar z) m₁)) := by
    rw [e1]
    exact Sim.toSimP ((Sim.equivalence β).trans (hx z hzL).2.1
      ((Sim.equivalence β).symm h2)) hm1z
  have sw' := SimP.rn_of_normStep h' sw
  rw [e2] at sw'
  refine ⟨hxn, (Sim.equivalence β).trans (.inr sw'.symm) hs'', ?_⟩
  have st : CStep NormRule β (openTerm m₁ (.fvar x)) (openTerm s₁ (.fvar x)) := by
    have := normStep_rn z x h'
    rwa [e1, e2] at this
  exact XTree.mono h3 (argLab_le_cStep headSafe_normRule st)

/-- `EtaN` from `λ(m₁ m₂)` to `n`, against a step `m₂ → s₂` under the binder: `λ(m₁ s₂)` is
still an `EtaN` redex with the same reduct `n` (`XTree.of_normStep`). -/
lemma etaN_appR_normJoin {β : Lab} (hβ : β ≠ .T) (L : Finset ℕ) {m₁ m₂ s₂ n : LTerm}
    (hn : n.lc)
    (hx : ∀ x ∉ L, x ∉ LTerm.fv n ∧ Sim β (openTerm m₁ (.fvar x)) n ∧
      XTree x (argLab (openTerm m₁ (.fvar x)) β) (openTerm m₂ (.fvar x)))
    {z : ℕ} (hzm₂ : z ∉ LTerm.fv m₂) (hzs : z ∉ LTerm.fv s₂)
    (h' : CStep NormRule (argLab (LTerm.openRec 0 (.fvar z) m₁) β) (LTerm.openRec 0 (.fvar z) m₂)
      (LTerm.openRec 0 (.fvar z) s₂)) :
    NormJoin β n (.abs (.app m₁ s₂)) := by
  refine ⟨n, n, .refl, .single (.root hβ (.inr (.mk (L ∪ {z}) hn (fun x hx' => ?_)))),
    .inl rfl⟩
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx'
  obtain ⟨h1, h2, h3⟩ := hx x hx'.1
  refine ⟨h1, h2, XTree.of_normStep h3 ?_⟩
  have := normStep_rn z x h'
  rw [show rn z x (LTerm.openRec 0 (.fvar z) m₂) = openTerm m₂ (.fvar x) from
      rn_openTerm_fresh hzm₂,
    show rn z x (LTerm.openRec 0 (.fvar z) s₂) = openTerm s₂ (.fvar x) from
      rn_openTerm_fresh hzs] at this
  rwa [show argLab (openTerm m₁ (.fvar x)) β = argLab (LTerm.openRec 0 (.fvar z) m₁) β by
    unfold LTerm.openTerm; rw [argLab_openRec, argLab_openRec]]

/-- `EtaN` at the root against any step: `EtaN`/`EtaN` (two witnesses, `~`-related),
`EtaN`/`AppDist` (closed by `AbsDist`, then `EtaN` in each component), a step in `M₁` (stability of
`M₁ ~ n`, `simNormComm`), a step in `M₂` (stability of the `x`-tree, `XTree.of_normStep`). -/
lemma EtaN.normJoin {β : Lab} (hβ : β ≠ .T) {a b c : LTerm} (r : EtaN β a b)
    (h2 : CStep NormRule β a c) (ha : Coherent a) : NormJoin β b c := by
  cases r with
  | mk L hn hx =>
    rename_i m₁ m₂
    generalize b = n at hn hx ⊢
    obtain ⟨L₀, hL₀⟩ := ha.abs_inv
    cases h2 with
    | root _ r2 =>
      rcases r2 with (r2 | r2 | r2) | r2
      · cases r2
      · cases r2
      · cases r2
      · cases r2 with
        | mk L' _ hx' =>
          fresh x ∉ L ∪ L' with ⟨hxL1, hxL2⟩
          exact ⟨_, _, .refl, .refl,
            (Sim.equivalence β).trans ((Sim.equivalence β).symm (hx x hxL1).2.1)
              (hx' x hxL2).2.1⟩
    | abs L' _ s' hs =>
      fresh z ∉ L ∪ L' ∪ L₀ ∪ LTerm.fv m₁ ∪ LTerm.fv m₂ ∪ LTerm.fv s' ∪ LTerm.fv n with
        ⟨hzL, hzL', hzL₀, hzm₁, hzm₂, hzs, -⟩
      have hcz := hL₀ z hzL₀
      have hm1z : Coherent (LTerm.openRec 0 (.fvar z) m₁) := (hcz.app_inv).1
      have k := hs z hzL'
      change CStep NormRule β (.app (LTerm.openRec 0 (.fvar z) m₁) (LTerm.openRec 0 (.fvar z) m₂))
        (LTerm.openRec 0 (.fvar z) s') at k
      generalize hq : LTerm.openRec 0 (.fvar z) s' = q at k
      generalize hm1 : LTerm.openRec 0 (.fvar z) m₁ = M₁ at k
      generalize hm2 : LTerm.openRec 0 (.fvar z) m₂ = M₂ at k
      cases k with
      | root _ r3 =>
        rcases r3 with (r3 | r3 | r3) | r3
        · cases r3
        · -- `EtaN` / `AppDist`
          cases r3 with
          | @mk α P₀ P₁ =>
            obtain ⟨p₀, p₁, rfl⟩ := openRec_fvar_eq_pair hm1
            simp only [LTerm.openRec, LTerm.pair.injEq] at hm1
            obtain ⟨-, rfl, rfl⟩ := hm1
            subst hm2
            simp only [LTerm.fv, Finset.mem_union, not_or] at hzm₁
            have hs' : s' = .pair α (.app p₀ m₂) (.app p₁ m₂) := by
              refine LTerm.openTerm_fvar_inj hzs ?_ ?_
              · simp only [LTerm.fv, Finset.mem_union, not_or]
                exact ⟨⟨hzm₁.1, hzm₂⟩, hzm₁.2, hzm₂⟩
              · unfold LTerm.openTerm; rw [hq]; rfl
            subst hs'
            exact etaN_appDist_normJoin hβ L hn hx hzL
        · cases r3
        · cases r3
      | @appL _ _ M₁' _ h' =>
        -- `EtaN` / step in `M₁`
        obtain ⟨s₁, s₂, rfl⟩ := openRec_fvar_eq_app hq
        simp only [LTerm.openRec, LTerm.app.injEq] at hq
        simp only [LTerm.fv, Finset.mem_union, not_or] at hzs
        subst hm2
        have e : s₂ = m₂ := LTerm.openTerm_fvar_inj hzs.2 hzm₂ hq.2
        subst s₂
        subst hm1
        rw [← hq.1] at h'
        exact etaN_appL_normJoin hβ L hn hx hzL hzm₁ hzs.1 hm1z h'
      | @appR _ _ _ M₂' h' =>
        -- `EtaN` / step in `M₂`
        obtain ⟨s₁, s₂, rfl⟩ := openRec_fvar_eq_app hq
        simp only [LTerm.openRec, LTerm.app.injEq] at hq
        simp only [LTerm.fv, Finset.mem_union, not_or] at hzs
        subst hm1
        have e : s₁ = m₁ := LTerm.openTerm_fvar_inj hzs.1 hzm₁ hq.1
        subst s₁
        subst hm2
        rw [← hq.2] at h'
        exact etaN_appR_normJoin hβ L hn hx hzm₂ hzs.2 h'

/-- A root step against any step: dispatch on the rule. -/
theorem NormRule.normJoin {β : Lab} (hβ : β ≠ .T) {a b c : LTerm} (r : NormRule β a b)
    (h2 : CStep NormRule β a c) (ha : Coherent a) : NormJoin β b c := by
  rcases r with (r | r | r) | r
  exacts [Cancel.normJoin hβ r h2 ha, AppDist.normJoin hβ r h2 ha, AbsDist.normJoin hβ r h2 ha,
      EtaN.normJoin hβ r h2 ha]

/-! ## Local confluence -/

/-- Steps in the function and in the argument commute (the argument's label only goes up). -/
lemma normJoin_app_app {β : Lab} (hβ : β ≠ .T) {t t' u u' : LTerm} (h₀ : CStep NormRule β t t')
    (h₁ : CStep NormRule (argLab t β) u u') (ht : Coherent t) (hu : Coherent u) :
    NormJoin β (.app t' u) (.app t u') := by
  obtain ⟨v, hv, hs⟩ := normStep_lift h₁ hu (argLab_le_cStep headSafe_normRule h₀)
  exact ⟨.app t' v, .app t' u', reflTransGen_of_reflGen_normStep
      (reflGen_map (fun w => .app t' w) (fun _ _ h => .appR h) hv),
    .single (.appL h₀), .inr (.app hβ (SimP.refl (coherent_of_normStep h₀ ht) _)
      (Sim.toSimP hs (coherent_of_reflGen hv hu)))⟩

/-- Local confluence of `NormStepAt β` modulo `~`, on coherent terms. -/
theorem normJoin_of_normStep_of_normStep {β : Lab} {a b c : LTerm} (h1 : CStep NormRule β a b)
    (h2 : CStep NormRule β a c) (ha : Coherent a) : NormJoin β b c := by
  induction h1 generalizing c with
  | root hβ r => exact NormRule.normJoin hβ r h2 ha
  | @abs L β t t' hs ih =>
    have hβ := CStep.ne_T (CStep.abs L t t' hs)
    cases h2 with
    | root _ r => exact (NormRule.normJoin hβ r (CStep.abs L t t' hs) ha).symm
    | abs L' _ t'' hs' =>
      obtain ⟨L₀, hL₀⟩ := ha.abs_inv
      fresh z ∉ L ∪ L' ∪ L₀ ∪ LTerm.fv t' ∪ LTerm.fv t'' with ⟨hzL, hzL', hzL₀, hz1, hz2⟩
      have hl := (hL₀ z hzL₀)
      exact NormJoin.abs hβ hz1 hz2 (coherent_of_normStep (hs z hzL) hl)
          (coherent_of_normStep (hs' z hzL') hl)
        (ih z hzL (hs' z hzL') (hL₀ z hzL₀))
  | @appL β t t' u h₀ ih =>
    have hβ := CStep.ne_T h₀
    obtain ⟨k1, k2⟩ := ha.app_inv
    cases h2 with
    | root _ r => exact (NormRule.normJoin hβ r (CStep.appL h₀) ha).symm
    | appL h₀' => exact NormJoin.app_left hβ (coherent_of_normStep h₀ k1) k2 (ih h₀' k1)
    | appR h₀' => exact normJoin_app_app hβ h₀ h₀' k1 k2
  | @appR β t u u' h₀ ih =>
    have hβ : β ≠ .T := by intro e; subst e; exact CStep.ne_T h₀ (argLab_T t)
    obtain ⟨k1, k2⟩ := ha.app_inv
    cases h2 with
    | root _ r => exact (NormRule.normJoin hβ r (CStep.appR h₀) ha).symm
    | appL h₀' => exact (normJoin_app_app hβ h₀' h₀ k1 k2).symm
    | appR h₀' => exact NormJoin.app_right hβ k1 (coherent_of_normStep h₀ k2) (ih h₀' k2)
  | @pairL β α a a' b h₀ ih =>
    have hβ : β ≠ .T := by intro e; subst e; exact CStep.ne_T h₀ (by simp [compLab])
    obtain ⟨_, k1, k2⟩ := ha.pair_inv
    cases h2 with
    | root _ r => exact (NormRule.normJoin hβ r (CStep.pairL h₀) ha).symm
    | pairL h₀' =>
      exact NormJoin.pair_left hβ (coherent_of_normStep (.pairL h₀) ha)
        (coherent_of_normStep (.pairL h₀') ha) (ih h₀' k1)
    | pairR h₀' => exact ⟨_, _, .single (.pairR h₀'), .single (.pairL h₀), .inl rfl⟩
  | @pairR β α a b b' h₀ ih =>
    have hβ : β ≠ .T := by intro e; subst e; exact CStep.ne_T h₀ (by simp [compLab])
    obtain ⟨_, k1, k2⟩ := ha.pair_inv
    cases h2 with
    | root _ r => exact (NormRule.normJoin hβ r (CStep.pairR h₀) ha).symm
    | pairL h₀' => exact ⟨_, _, .single (.pairL h₀'), .single (.pairR h₀), .inl rfl⟩
    | pairR h₀' =>
      exact NormJoin.pair_right hβ (coherent_of_normStep (.pairR h₀) ha)
        (coherent_of_normStep (.pairR h₀') ha) (ih h₀' k2)

/-- On `Coherent` terms, `NormStepAt β` is confluent modulo `~`. -/
theorem normStep_confluent_modulo (β : Lab) : ∀ a, Coherent a → ∀ b c,
    ReflTransGen (NormStepAt β) a b → ReflTransGen (NormStepAt β) a c →
    Rewriting.JoinModulo (NormStepAt β) (Sim β) b c :=
  Rewriting.joinModulo_of_wellFounded Coherent (fun _ _ ha h => coherent_of_normStep h ha)
    (Sim.equivalence β) (normStep_wellFounded β)
    (simNormComm β) (fun _ _ _ ha h1 h2 => normJoin_of_normStep_of_normStep h1 h2 ha)

/-- `NormalFormAt β` normal forms of a `Coherent` term are unique modulo `~`. -/
theorem NormalFormAt.sim_of_coherent {β : Lab} {a b c : LTerm} (ha : Coherent a)
    (hb : NormalFormAt β a b) (hc : NormalFormAt β a c) : Sim β b c := by
  obtain ⟨d, e, hbd, hce, de⟩ := normStep_confluent_modulo β a ha b c hb.1 hc.1
  rw [NormalAt.eq_of_reflTransGen hb.2 hbd, NormalAt.eq_of_reflTransGen hc.2 hce]
  exact de

end LabSys

end SPEta
