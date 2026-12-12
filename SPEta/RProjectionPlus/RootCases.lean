import SPEta.RProjectionPlus.SimAndXTrees
import SPEta.PProjection.Result

/-!
# `ParSplit` against `NormStepAt`: the root cases

The cases of the commutation of `SplitDev` with `NormStepAt` (`RProjectionPlus.normComm`) where the
`NormRule` step is at the root. All results are uniform in `sp`.

In this file `can` is `Cancel`, `δb` is `AppDist`, `λb` is `AbsDist`, `η` is `EtaN`, `[a,b]_α` is
`.pair α a b`, and `π`, `π₀`, `π₁` are the constants `.D`, `.F`, `.S`.

## Main results

* `parSplit_cancel`, `parSplit_appDist`, `parSplit_absDist`: a `PairRule` step at the root against
  `ParSplit` is matched by one `NormStepAt` step of the development;
* `parSplit_macro`: `λb` on the `λ` of a `β`-redex, matched with the macro `λb;δb`;
* `etaN_root_case`, `etaN_beta_case`: the two `η` cases (the `dev` subcases are vacuous by
  `RProjectionPlus.eta_dev_false`);
* `splitResult_normRule_root`: a `NormRule` step at the root, as a `SplitResult`;
* `ArgNormStep` (the `NormStepAt` steps of each tag) with `argNormStep_of_dev`, and `chain_T`.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace RProjectionPlus

variable {sp : Bool}

open LabTerm LTerm LabSys LabRename Relation RProjectionPlus RProjection

/-- At `.T`, every `MoveAll` path is a `Chain`. -/
lemma chain_T {ℓh : Lab} {a b : LTerm} (h : ReflTransGen (MoveAll .T) a b) :
    Chain .T ℓh a b := by
  induction h with
  | refl => exact .refl (chainTerm_T _ _)
  | tail _ s ih => exact ih.tail s (chainTerm_T _ _)

/-! ## `PairRule` at the root: `can`, `δb`, `λb` -/

/-- `can` at the root against `ParSplit`: one `NormStepAt` step of the development. -/
theorem parSplit_cancel {β : Lab} (hβ : β ≠ .T) {M M' d : LTerm} (h : Cancel β M M')
    (hp : ParSplit sp β M d) :
    ∃ d', ParSplit sp β M' d' ∧ NormStepAt β d d' := by
  cases h with
  | @mk α a₀ a₁ i hpre =>
    obtain ⟨-, d₀, d₁, rfl, -, -, k0, k1⟩ := hp.pair_left hβ
    have hle := compLab_le_of_pre hβ hpre
    cases i
    · exact ⟨d₀, k0.mono hle, normStep_cancel_left hβ hpre⟩
    · exact ⟨d₁, k1.mono hle, normStep_cancel_right hβ hpre⟩

/-- `δb` at the root against `ParSplit`: one `NormStepAt` step of the development. -/
theorem parSplit_appDist {β : Lab} (hβ : β ≠ .T) {M M' d : LTerm} (h : AppDist β M M')
    (hp : ParSplit sp β M d) :
    ∃ d', ParSplit sp β M' d' ∧ NormStepAt β d d' := by
  cases h with
  | @mk α a₀ a₁ r =>
    cases hp with
    | tpos => exact absurd rfl hβ
    | @app _ _ dp _ dr _ k1 k2 =>
      obtain ⟨-, d₀, d₁, rfl, c, c', k0, k1⟩ := k1.pair_left hβ
      have hr : ParSplit sp .nil r dr := by
        have e : argLab (.pair α a₀ a₁) β = .nil := argLab_pair_of_ne_T α a₀ a₁ hβ
        rw [e] at k2; exact k2
      have h0 : compLab α false β ≠ .T := compLab_ne_T_of_ne_T hβ α false
      have h1 : compLab α true β ≠ .T := compLab_ne_T_of_ne_T hβ α true
      refine ⟨.pair α (.app d₀ dr) (.app d₁ dr), .pair hβ ?_ ?_
        (.app h0 k0 (hr.mono (LabLe.nil_le _))) (.app h1 k1 (hr.mono (LabLe.nil_le _))),
        .root hβ (.inl (.inr (.inl .mk)))⟩
      · exact c.appL (erase_lc hr.coherent.1.lc)
      · exact c'.appL (erase_lc hr.coherent.2.lc)
    | dev hm h' => cases h' <;> exact absurd rfl hm

/-- `λb` at the root against `ParSplit`: one `NormStepAt` step of the development. -/
theorem parSplit_absDist {β : Lab} (hβ : β ≠ .T) {M M' d : LTerm} (h : AbsDist β M M')
    (hp : ParSplit sp β M d) :
    ∃ d', ParSplit sp β M' d' ∧ NormStepAt β d d' := by
  cases h with
  | @mk α a b =>
    obtain ⟨t', rfl, L, hL⟩ := hp.abs_inv hβ
    replace hL : ∀ x ∉ L, ParSplit sp β (.pair α (openTerm a (.fvar x)) (openTerm b (.fvar x)))
        (openTerm t' (.fvar x)) := hL
    obtain ⟨x₀, hx₀⟩ := exists_notMem_finset L
    obtain ⟨s₀, s₁, rfl⟩ : ∃ s₀ s₁, t' = .pair α s₀ s₁ := by
      obtain ⟨-, a', b', e, -⟩ := (hL x₀ hx₀).pair_left hβ
      exact openRec_fvar_eq_pair e
    have k : ∀ x ∉ L, Conv (erase (openTerm a (.fvar x))) (erase (openTerm b (.fvar x))) ∧
        Conv (erase (openTerm s₀ (.fvar x))) (erase (openTerm s₁ (.fvar x))) ∧
        ParSplit sp (compLab α false β) (openTerm a (.fvar x)) (openTerm s₀ (.fvar x)) ∧
        ParSplit sp (compLab α true β) (openTerm b (.fvar x)) (openTerm s₁ (.fvar x)) := by
      intro x hx
      obtain ⟨-, _, _, e, c, c', k0, k1⟩ := (hL x hx).pair_left hβ
      simp only [LTerm.openTerm, LTerm.openRec, LTerm.pair.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact ⟨c, c', k0, k1⟩
    have h0 : compLab α false β ≠ .T := compLab_ne_T_of_ne_T hβ α false
    have h1 : compLab α true β ≠ .T := compLab_ne_T_of_ne_T hβ α true
    exact ⟨.pair α (.abs s₀) (.abs s₁),
      .pair hβ (conv_abs (fun x hx => (k x hx).1)) (conv_abs (fun x hx => (k x hx).2.1))
        (.abs L _ _ h0 (fun x hx => (k x hx).2.2.1)) (.abs L _ _ h1 (fun x hx => (k x hx).2.2.2)),
      .root hβ (.inl (.inr (.inr .mk)))⟩

/-! ## `λb` on the `λ` of a contracted `β`, with the macro `λb;δb` -/

/-- `λb` on the `λ` of a `β`-redex `(λ[A,B]_α) R` with `ParSplit` development `d`: the result
`[λA,λB]_α R` reaches `[(λA)R, (λB)R]_α` by `δb`; and either `d` is a pair of the two contracted
`β`-redexes, developed from `[(λA)R, (λB)R]_α`, or `d` reaches by `NormStepAt` a development of
`[λA,λB]_α R`. -/
theorem parSplit_macro {β : Lab} (hβ : β ≠ .T) {α : List Bool} {A B R d : LTerm}
    (hp : ParSplit sp β (.app (.abs (.pair α A B)) R) d) :
    ReflTransGen (NormStepAt β) (.app (.pair α (.abs A) (.abs B)) R)
      (.pair α (.app (.abs A) R) (.app (.abs B) R)) ∧
    ((∃ s₀ s₁ R', d = .pair α (openTerm s₀ R') (openTerm s₁ R') ∧
        ParSplit sp β (.pair α (.app (.abs A) R) (.app (.abs B) R)) d) ∨
      ∃ d', ParSplit sp β (.app (.pair α (.abs A) (.abs B)) R) d' ∧
        ReflTransGen (NormStepAt β) d d') := by
  refine ⟨.single (.root hβ (.inl (.inr (.inl .mk)))), ?_⟩
  have h0 : compLab α false β ≠ .T := compLab_ne_T_of_ne_T hβ α false
  have h1 : compLab α true β ≠ .T := compLab_ne_T_of_ne_T hβ α true
  cases hp with
  | tpos => exact absurd rfl hβ
  | @app _ _ f' _ R' _ kf kR =>
    right
    obtain ⟨d', hd', st⟩ := parSplit_absDist hβ .mk kf
    refine ⟨.app d' R', .app hβ hd' ?_, .single (.appL st)⟩
    have e1 : argLab (.abs (.pair α A B)) β = .nil := by simp [argLab, hβ]
    have e2 : argLab (.pair α (.abs A) (.abs B)) β = .nil := argLab_pair_of_ne_T _ _ _ hβ
    rw [e1] at kR; rw [e2]; exact kR
  | @beta L _ _ t' _ R' _ hL kR =>
    left
    have hL₀ := hL
    replace hL : ∀ x ∉ L, ParSplit sp β (.pair α (openTerm A (.fvar x)) (openTerm B (.fvar x)))
        (openTerm t' (.fvar x)) := hL
    obtain ⟨x₀, hx₀⟩ := exists_notMem_finset L
    obtain ⟨s₀, s₁, rfl⟩ : ∃ s₀ s₁, t' = .pair α s₀ s₁ := by
      obtain ⟨-, a', b', e, -⟩ := (hL x₀ hx₀).pair_left hβ
      exact openRec_fvar_eq_pair e
    have k : ∀ x ∉ L,
        ParSplit sp (compLab α false β) (openTerm A (.fvar x)) (openTerm s₀ (.fvar x)) ∧
        ParSplit sp (compLab α true β) (openTerm B (.fvar x)) (openTerm s₁ (.fvar x)) := by
      intro x hx
      obtain ⟨-, _, _, e, -, -, k0, k1⟩ := (hL x hx).pair_left hβ
      simp only [LTerm.openTerm, LTerm.openRec, LTerm.pair.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact ⟨k0, k1⟩
    have hd := (SplitDev.beta L hβ hL₀ kR).coherent
    refine ⟨s₀, s₁, R', rfl, .pair hβ ?_ hd.2.pair_inv.1
      (.beta L h0 (fun x hx => (k x hx).1) kR) (.beta L h1 (fun x hx => (k x hx).2) kR)⟩
    obtain ⟨hf, hR⟩ := Coherent.app_inv hd.1
    obtain ⟨L', hL'⟩ := hf.abs_inv
    have hA : Coherent (.abs A) := .abs L' A (fun y hy => (hL' y hy).pair_inv.2.1)
    exact Conv.app_cong (erase_lc hA.lc) (erase_lc hR.lc)
      (conv_abs (L := L') (fun y hy => (hL' y hy).pair_inv.1)) (.refl _)
  | dev hm h' => cases h' <;> exact absurd rfl hm

/-! ## The two `η` cases -/

/-- An `η` step at the root against `ParSplit`, with a `Wf`-tracked chain. -/
theorem etaN_root_case {β : Lab} {M n d : LTerm} (hβ : β ≠ .T) (cM : Coherent M) (hw : Wf β M)
    (he : EtaN β M n) (hp : ParSplit sp β M d) :
    ∃ M'' d', ReflTransGen (NormStepAt β) n M'' ∧ ParSplit sp β M'' d' ∧
      ChainCatchesUp β .nil d d' := by
  have wn : Wf β n := wf_eta he hw
  obtain ⟨L, hnl, hL⟩ := he
  rename_i m₁ m₂
  obtain ⟨t₁, rfl, L', hL'⟩ := hp.abs_inv hβ
  obtain ⟨z, hz⟩ := exists_notMem_finset
    (L ∪ L' ∪ LTerm.fv m₁ ∪ LTerm.fv m₂ ∪ LTerm.fv t₁ ∪ LTerm.fv n)
  simp only [Finset.mem_union, not_or] at hz
  obtain ⟨⟨⟨⟨⟨zL, zL'⟩, zm₁⟩, zm₂⟩, zt₁⟩, zn⟩ := hz
  obtain ⟨-, hsim, htree⟩ := hL z zL
  have cbody : Coherent (openTerm (.app m₁ m₂) (.fvar z)) := coherent_openTerm cM (.fvar z)
  have hwz : Wf (argLab m₁ β) (openTerm m₂ (.fvar z)) := by
    have := hw.2.2.2
    unfold LTerm.openTerm; exact (wf_openRec 0 z m₂ _).2 this
  have hpz : ParSplit sp β (.app (openTerm m₁ (.fvar z)) (openTerm m₂ (.fvar z)))
      (openTerm t₁ (.fvar z)) := hL' z zL'
  have cA : Coherent (openTerm m₁ (.fvar z)) := by
    have : Coherent (.app (openTerm m₁ (.fvar z)) (openTerm m₂ (.fvar z))) := cbody
    exact (Coherent.app_inv this).1
  rw [← argLab_openRec 0 z β m₁] at hwz
  change Wf (argLab (openTerm m₁ (.fvar z)) β) _ at hwz
  generalize hA : openTerm m₁ (.fvar z) = A0 at hpz hsim htree hwz cA
  generalize hB : openTerm m₂ (.fvar z) = B0 at hpz htree hwz
  generalize hq : openTerm t₁ (.fvar z) = q at hpz
  cases hpz with
  | tpos => exact absurd rfl hβ
  | @app _ _ A' _ B' _ pA pB =>
    obtain ⟨c₁, pc, sc, fc⟩ := simP_parSplit pA (Sim.toSimP hsim cA)
    have zc : z ∉ LTerm.fv c₁ := fc z zn
    obtain ⟨s₁, s₂, rfl⟩ := openRec_fvar_eq_app hq
    simp only [LTerm.openTerm, LTerm.openRec, LTerm.app.injEq] at hq
    obtain ⟨e₁, e₂⟩ := hq
    have zs : z ∉ LTerm.fv s₁ ∧ z ∉ LTerm.fv s₂ := by
      simpa [LTerm.fv] using zt₁
    have tB' : XTree z (argLab A' β) B' :=
      XTree.mono (xTree_parSplit htree pB) (pA.argLab_le hβ)
    have ηs : EtaN β (.abs (.app s₁ s₂)) c₁ := by
      refine .mk (LTerm.fv c₁ ∪ {z}) pc.coherent.2.lc (fun x hx => ?_)
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
      refine ⟨hx.1, ?_, ?_⟩
      · have := Sim.rn z x sc
        rwa [rn_not_fv zc, ← e₁, ← LTerm.openTerm, rn_openTerm_fresh zs.1] at this
      · have := XTree.rn_self (y := x) tB'
        rw [← e₂, ← LTerm.openTerm, rn_openTerm_fresh zs.2, ← e₁] at this
        unfold LTerm.openTerm at this ⊢
        rw [argLab_openRec] at this ⊢
        exact this
    exact ⟨n, c₁, .refl, pc,
      ChainCatchesUp.of_reflTransGen_normStep (.single (.root hβ (.inr ηs)))
          (chainTerm_nil (pc.wf wn))⟩
  | @beta L₂ _ s s' _ u' _ ps pu =>
    have hnil : argLab (.abs s) β = .nil := by simp [argLab, hβ]
    rw [hnil] at htree hwz
    have eu : u' = B0 := xTree_parSplit_eq htree (by simp) pu
    subst eu
    obtain ⟨c₁, pc, sc, fc⟩ := simP_parSplit (SplitDev.abs L₂ s s' hβ ps) (Sim.toSimP hsim cA)
    have zc : z ∉ LTerm.fv c₁ := fc z zn
    obtain ⟨s₁, rfl, -⟩ := (Sim.toSimP sc (SplitDev.abs L₂ s s' hβ ps).coherent.2).abs_left hβ
    have zs₁ : z ∉ LTerm.fv s₁ := zc
    have cs₁ : Coherent (.abs s₁) := pc.coherent.2
    have ws₁ : Wf β (openTerm s₁ (.fvar z)) := (wf_openRec 0 z s₁ β).2 (pc.wf wn).2
    have cu : Coherent u' := coherent_tree htree (by simp)
    have k₁ := chain_lsubst_xTree htree (by simp) hwz (coherent_openTerm cs₁ (.fvar z)) ws₁
    have e : lsubst z u' (openTerm s₁ (.fvar z)) = openTerm s₁ u' := by
      unfold LTerm.openTerm; exact lsubst_openTerm_fresh u' s₁ 0 zs₁
    rw [e] at k₁
    have k₂ := wabs_close hβ zs₁ k₁ (coherent_openTerm cs₁ (.fvar z))
    have sm : SimP β (openTerm s₁ u') (openTerm s' u') :=
      simP_openTerm (Sim.toSimP sc (SplitDev.abs L₂ s s' hβ ps).coherent.2).symm hβ (SimP.refl cu _)
    have k₃ : SimP β (.abs (LabRename.closeRec 0 z (openTerm s₁ u')))
        (.abs (LabRename.closeRec 0 z (openTerm s' u'))) :=
      simP_abs_close hβ (coherent_openTerm cs₁ cu) sm.lc.2 (.inr sm)
    rw [← hq, closeRec_openTerm_fvar zt₁] at k₃
    exact ⟨n, _, .refl, pc, ⟨_, .refl, k₂.tail (.inl (.inr k₃)) (chainTerm_nil (k₃.wf k₂.last.1))⟩⟩
  | dev hm h' => exact (eta_dev_false hm h' htree hsim zn hnl).elim

/-- `n u` catches up with the substituted development `A' B'` of an `η`-body `A0 B0` with
`A0 ~ n`, when the body is developed as an application. -/
theorem etaN_beta_case_app {β : Lab} {z : ℕ} {A0 B0 A' B' n u u' : LTerm} (hβ : β ≠ .T)
    (hu : ParSplit sp .nil u u') (wu' : Wf .nil u') (wn : Wf β n) (zn : z ∉ LTerm.fv n)
    (hsim : Sim β A0 n) (cA : Coherent A0) (htree : XTree z (argLab A0 β) B0)
    (hwz : Wf (argLab A0 β) B0) (pA : ParSplit sp β A0 A')
    (pB : ParSplit sp (argLab A0 β) B0 B') :
    ∃ M'' d', ReflTransGen (NormStepAt β) (.app n u) M'' ∧ ParSplit sp β M'' d' ∧
      ChainCatchesUp β .nil (lsubst z u' (.app A' B')) d' := by
  have cu' : Coherent u' := hu.coherent.2
  obtain ⟨c₁, pc, sc, fc⟩ := simP_parSplit pA (Sim.toSimP hsim cA)
  have zc : z ∉ LTerm.fv c₁ := fc z zn
  have cA' := pA.coherent.2
  have cB' := pB.coherent.2
  have hle := pA.argLab_le hβ
  have tB' : XTree z (argLab A' β) B' := XTree.mono (xTree_parSplit htree pB) hle
  have wB' : Wf (argLab A' β) B' := wf_mono (pB.wf hwz) hle
  simp only [lsubst]
  have wc₁ : Wf β c₁ := pc.wf wn
  have hD1 : ChainCatchesUp β .nil (lsubst z u' A') c₁ := by
    have s := simP_lsubst z (SimP.refl cu' .nil) (Sim.toSimP sc cA')
    rw [lsubst_not_fv zc] at s
    exact ⟨_, .refl, .single (chainTerm_nil wc₁) (.inl (.inr s.symm))
        (chainTerm_nil (s.symm.wf wc₁))⟩
  have hD2 : ChainCatchesUp (argLab A' β) .nil (lsubst z u' B') u' := by
    by_cases hT : argLab A' β = .T
    · rw [hT] at tB' ⊢
      obtain ⟨e, ne, ge⟩ := catchesUp_T_tree tB' cB' cu'
      exact ⟨e, ne, chain_T ge⟩
    obtain ⟨R, hR, hr⟩ := reduceTree tB' (LabLe.refl _) hT wB'
    obtain ⟨e, ne, ge⟩ := exists_chain_lsubst_rTree cu' _ R hR hT (wf_mono wu' (LabLe.nil_le _))
    exact ⟨e, (hr u').trans ne, ge⟩
  have cD1 := coherent_lsubst z cu' cA'
  have cD2 := coherent_lsubst z cu' cB'
  refine ⟨.app n u, .app c₁ u', .refl, .app hβ pc (hu.mono (LabLe.nil_le _)), ?_⟩
  exact chainCatchesUp_app hβ hD1 (hD2.mono cD2 cu' (argLab_le_lsubst z u' β A')) cD1
    pc.coherent.2 cD2 cu' wu'

/-- `n u` catches up with the substituted development of an `η`-body `(λ s) B0` with
`λ s ~ n`, when the development contracts the body. -/
theorem etaN_beta_case_beta {β : Lab} {z : ℕ} {L₂ : Finset ℕ} {s s' B0 u₀ n u u' : LTerm}
    (hβ : β ≠ .T) (hu : ParSplit sp .nil u u') (wu' : Wf .nil u') (wn : Wf β n)
    (zn : z ∉ LTerm.fv n) (hsim : Sim β (.abs s) n) (cA : Coherent (.abs s))
    (htree : XTree z (argLab (.abs s) β) B0) (hwz : Wf (argLab (.abs s) β) B0)
    (ps : ∀ x ∉ L₂, ParSplit sp β (openTerm s (.fvar x)) (openTerm s' (.fvar x)))
    (pu₀ : ParSplit sp .nil B0 u₀) :
    ∃ M'' d', ReflTransGen (NormStepAt β) (.app n u) M'' ∧ ParSplit sp β M'' d' ∧
      ChainCatchesUp β .nil (lsubst z u' (openTerm s' u₀)) d' := by
  have cu' : Coherent u' := hu.coherent.2
  have hnil : argLab (.abs s) β = .nil := by simp [argLab, hβ]
  rw [hnil] at htree hwz
  have eu := xTree_parSplit_eq htree (by simp) pu₀
  subst eu
  have pabs : ParSplit sp β (.abs s) (.abs s') := .abs L₂ s s' hβ ps
  obtain ⟨c₁, pc, sc, fc⟩ := simP_parSplit pabs (Sim.toSimP hsim cA)
  have zc : z ∉ LTerm.fv c₁ := fc z zn
  have sc' := Sim.toSimP sc pabs.coherent.2
  obtain ⟨s₁, rfl, -⟩ := sc'.abs_left hβ
  obtain ⟨s₀, rfl, -⟩ := (Sim.toSimP hsim cA).abs_left hβ
  obtain ⟨_, ⟨⟩, L₃, h₃⟩ := pc.abs_inv hβ
  have zs₁ : z ∉ LTerm.fv s₁ := zc
  have cs₁ : Coherent (.abs s₁) := pc.coherent.2
  have cB := coherent_tree htree (by simp)
  have s1 : SimP β (openTerm s₁ u₀) (openTerm s' u₀) :=
    simP_openTerm sc'.symm hβ (SimP.refl cB _)
  have s2 := simP_lsubst z (SimP.refl cu' .nil) s1
  have e2 : lsubst z u' (openTerm s₁ u₀) = openTerm s₁ (lsubst z u' u₀) := by
    unfold LTerm.openTerm; rw [lsubst_openRec_gen z cu'.lc u₀ s₁ 0, lsubst_not_fv zs₁]
  rw [e2] at s2
  have kNil : ChainCatchesUp .nil .nil (lsubst z u' u₀) u' := by
    obtain ⟨R, hR, hr⟩ := reduceTree htree (LabLe.refl _) (by simp) hwz
    obtain ⟨e, ne, ge⟩ := exists_chain_lsubst_rTree cu' _ R hR (by simp) wu'
    exact ⟨e, (hr u').trans ne, ge⟩
  have kX := chainCatchesUp_openTerm_arg cs₁ (pc.wf wn) (coherent_lsubst z cu' cB) cu' kNil
  exact ⟨_, _, .refl, .beta L₃ hβ h₃ hu, ChainCatchesUp.sim_left (.inr s2) kX⟩

/-- `η` on the `λ` of a `β`-redex contracted by the development, against `ParSplit`, with a
`Wf`-tracked chain. -/
theorem etaN_beta_case {β : Lab} {L : Finset ℕ} {t t' u u' n : LTerm}
    (hβ : β ≠ .T) (cM : Coherent (.app (.abs t) u)) (hw : Wf β (.app (.abs t) u))
    (hb : ∀ x ∉ L, ParSplit sp β (openTerm t (.fvar x)) (openTerm t' (.fvar x)))
    (hu : ParSplit sp .nil u u')
    (he : EtaN β (.abs t) n) :
    ∃ M'' d', ReflTransGen (NormStepAt β) (.app n u) M'' ∧ ParSplit sp β M'' d' ∧
      ChainCatchesUp β .nil (openTerm t' u') d' := by
  have wn : Wf β n := wf_eta he hw.2.1
  obtain ⟨L₀, hnl, hL⟩ := he
  rename_i m₁ m₂
  have cu' : Coherent u' := hu.coherent.2
  have wu : Wf .nil u := by
    have e : argLab (.abs (.app m₁ m₂)) β = .nil := by simp [argLab, hβ]
    have := hw.2.2; rw [e] at this; exact this
  have wu' : Wf .nil u' := hu.wf wu
  have cabs : Coherent (.abs (.app m₁ m₂)) := (Coherent.app_inv cM).1
  obtain ⟨z, hz⟩ := exists_notMem_finset
    (L₀ ∪ L ∪ LTerm.fv m₁ ∪ LTerm.fv m₂ ∪ LTerm.fv t' ∪ LTerm.fv n)
  simp only [Finset.mem_union, not_or] at hz
  obtain ⟨⟨⟨⟨⟨zL₀, zL⟩, zm₁⟩, zm₂⟩, zt'⟩, zn⟩ := hz
  obtain ⟨-, hsim, htree⟩ := hL z zL₀
  have cbody : Coherent (openTerm (.app m₁ m₂) (.fvar z)) := coherent_openTerm cabs (.fvar z)
  have hwz : Wf (argLab m₁ β) (openTerm m₂ (.fvar z)) := by
    have := hw.2.1.2.2.2
    unfold LTerm.openTerm; exact (wf_openRec 0 z m₂ _).2 this
  have hpz : ParSplit sp β (.app (openTerm m₁ (.fvar z)) (openTerm m₂ (.fvar z)))
      (openTerm t' (.fvar z)) := hb z zL
  have cA : Coherent (openTerm m₁ (.fvar z)) := by
    have : Coherent (.app (openTerm m₁ (.fvar z)) (openTerm m₂ (.fvar z))) := cbody
    exact (Coherent.app_inv this).1
  have dsub : openTerm t' u' = lsubst z u' (openTerm t' (.fvar z)) := by
    unfold LTerm.openTerm; exact (lsubst_openTerm_fresh u' t' 0 zt').symm
  rw [dsub]
  rw [← argLab_openRec 0 z β m₁] at hwz
  change Wf (argLab (openTerm m₁ (.fvar z)) β) _ at hwz
  generalize hA : openTerm m₁ (.fvar z) = A0 at hpz hsim htree hwz cA
  generalize hB : openTerm m₂ (.fvar z) = B0 at hpz htree hwz
  generalize hq : openTerm t' (.fvar z) = q at hpz ⊢
  cases hpz with
  | tpos => exact absurd rfl hβ
  | @app _ _ A' _ B' _ pA pB => exact etaN_beta_case_app hβ hu wu' wn zn hsim cA htree hwz pA pB
  | @beta _ _ s s' _ u₀ _ ps pu₀ =>
    exact etaN_beta_case_beta hβ hu wu' wn zn hsim cA htree hwz ps pu₀
  | dev hm h' => exact (eta_dev_false hm h' htree hsim zn hnl).elim

/-! ## The root case -/

/-- The conclusion of the commutation of `SplitDev sp m β M d` with a step `M → M'`:
`ArgNormSteps m β M' M''`, `SplitDev sp m β M'' d'`, and `ChainCatchesUp β (argLab M β) d d'` (the
new development `d'` reaches by a `Chain` with head bound `argLab M β` a `NormStepAt`-reduct of
`d`). -/
def SplitResult (sp : Bool) (m : Tag) (β : Lab) (M M' d : LTerm) : Prop :=
  ∃ M'' d', ArgNormSteps m β M' M'' ∧ SplitDev sp m β M'' d' ∧ ChainCatchesUp β (argLab M β) d d'

/-- At a term without a fixed head, the head bound `.nil` lifts to a `SplitResult`. -/
lemma splitResult_of_not_fixedHead {β : Lab} (hβ : β ≠ .T) {M M' d : LTerm} (hM : ¬ FixedHead M)
    (h : ∃ M'' d', ReflTransGen (NormStepAt β) M' M'' ∧ ParSplit sp β M'' d' ∧
      ChainCatchesUp β .nil d d') :
    SplitResult sp .tm β M M' d := by
  obtain ⟨M'', d', n, p, k⟩ := h
  exact ⟨M'', d', n, p, k.of_notFixed hβ hM⟩

/-- A `NormRule` step at the root against `ParSplit`, as a `SplitResult`. -/
theorem splitResult_normRule_root {β : Lab} (hβ : β ≠ .T) {M M' d : LTerm} (cM : Coherent M)
    (hw : Wf β M) (r : NormRule β M M') (hp : ParSplit sp β M d) : SplitResult sp .tm β M M' d := by
  have wM' : Wf β M' := wf_normStep (.root hβ r) hw
  refine splitResult_of_not_fixedHead hβ (headSafe_normRule _ _ _ r) ?_
  rcases r with (h | h | h) | h
  · obtain ⟨d', p, s⟩ := parSplit_cancel hβ h hp
    exact ⟨M', d', .refl, p, ChainCatchesUp.of_reflTransGen_normStep (.single s)
        (chainTerm_nil (p.wf wM'))⟩
  · obtain ⟨d', p, s⟩ := parSplit_appDist hβ h hp
    exact ⟨M', d', .refl, p, ChainCatchesUp.of_reflTransGen_normStep (.single s)
        (chainTerm_nil (p.wf wM'))⟩
  · obtain ⟨d', p, s⟩ := parSplit_absDist hβ h hp
    exact ⟨M', d', .refl, p, ChainCatchesUp.of_reflTransGen_normStep (.single s)
        (chainTerm_nil (p.wf wM'))⟩
  · exact etaN_root_case hβ cM hw h hp

/-! ## `NormStepAt` steps per tag -/

/-- The `NormStepAt` steps handled for each tag: any for `tm`; for a split tag, a step inside the
argument `P` of `π₀ P`, `π₁ P`, `π P y`, `π y P` (the only steps such a term has:
`argNormStep_of_dev`). -/
abbrev ArgNormStep : Tag → Lab → LTerm → LTerm → Prop := ArgRel NormStepAt

lemma no_root_app {β : Lab} {h P M' : LTerm} (hh : h = .F ∨ h = .S ∨ ∃ Y, h = .app .D Y)
    (r : NormRule β (.app h P) M') : False := by
  rcases hh with rfl | rfl | ⟨Y, rfl⟩ <;> rcases r with (h | h | h) | h <;> cases h

/-- **No `NormRule` fires at a split/base root**, and the shared `y` sits at `.T`: every
`NormStepAt` step from the source of a non-`tm` derivation is inside its argument. -/
theorem argNormStep_of_dev {m : Tag} (hm : m ≠ .tm) {β : Lab} {M d M' : LTerm}
    (h : SplitDev sp m β M d)
    (hs : NormStepAt β M M') : ArgNormStep m β M M' := by
  have hβ := h.ne_T hm
  cases m with
  | tm => exact absurd rfl hm
  | f =>
    obtain ⟨P, rfl⟩ := h.f_inv
    cases hs with
    | root _ r => exact (no_root_app (.inl rfl) r).elim
    | appL hs₁ => exact (no_step_F hs₁).elim
    | appR hs₁ => exact ⟨P, _, rfl, rfl, hs₁⟩
  | s =>
    obtain ⟨P, rfl⟩ := h.s_inv
    cases hs with
    | root _ r => exact (no_root_app (.inr (.inl rfl)) r).elim
    | appL hs₁ => exact (no_step_S hs₁).elim
    | appR hs₁ => exact ⟨P, _, rfl, rfl, hs₁⟩
  | l =>
    obtain ⟨P, y, rfl, hh⟩ := h.l_inv
    cases hs with
    | root _ r => exact (no_root_app (.inr (.inr ⟨P, rfl⟩)) r).elim
    | appL hs₁ =>
      cases hs₁ with
      | root _ r => rcases r with (h | h | h) | h <;> cases h
      | appL hs₂ => exact (no_step_D hs₂).elim
      | appR hs₂ => exact ⟨P, _, y, rfl, rfl, hs₂⟩
    | appR hs₁ =>
      exact absurd (argLab_appD_T hβ hh P) (CStep.ne_T hs₁)
  | r =>
    obtain ⟨y, P, rfl, hh⟩ := h.r_inv
    cases hs with
    | root _ r => exact (no_root_app (.inr (.inr ⟨y, rfl⟩)) r).elim
    | appL hs₁ =>
      cases hs₁ with
      | root _ r => rcases r with (h | h | h) | h <;> cases h
      | appL hs₂ => exact (no_step_D hs₂).elim
      | appR hs₂ => exact absurd (argLab_D_T hβ hh) (CStep.ne_T hs₂)
    | appR hs₁ => exact ⟨y, P, _, rfl, rfl, hs₁⟩

end RProjectionPlus

end SPEta
