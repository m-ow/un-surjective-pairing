import SPEta.RProjectionPlus.WfChains

/-!
# `ChainCatchesUp`: congruences, trees of copies, and the argument case

Producers of `RProjectionPlus.ChainCatchesUp` chains: every chain term is `Wf` at the chain label.
The `NormStepAt` sides come from `RProjection/EtaCases`.

In this file `~` is `Sim`, `<>` is the label `.nil`, `[a,b]_α` is `.pair α a b`, `α ≤ β` is
`Pre α β`, and `η` is the rule `EtaN`.

## Main results

* `chainCatchesUp_app`, `chainCatchesUp_appR`, `chainCatchesUp_pair`, `chainCatchesUp_abs`: the
  congruences of `ChainCatchesUp`;
* `chain_fvar_xTree`, `chain_lsubst_xTree`: a variable expanded into a `Wf` tree of copies (partial
  trees keep the indices of the final tree, which is `Wf`);
* `chain_lsubst_rTree`, `exists_chain_lsubst_rTree`: the copy lemma (each `DupStep` has index
  equal to the label of its node);
* `chain_lsubst`, `chainCatchesUp_openTerm_arg`: the argument chain copied into every occurrence; a
  variable in head position has its argument at `<>`, where it is `Wf`, so the doubling of a fixed
  head substituted for it does not break `Wf`.

The two `η` cases are in `RootCases` (`etaN_root_case`, `etaN_beta_case`, uniform in `sp`), and
the body case is `RProjectionPlus.chainCatchesUp_openTerm_body`.
-/

namespace SPEta

open PreTerm (openTerm closeRec)

set_option autoImplicit false

namespace RProjectionPlus

open LabTerm LTerm LabSys LabRename RProjection RProjectionPlus Relation

/-! ## Helpers -/

lemma argLab_ne_T_of {β : Lab} (hβ : β ≠ .T) {f : LTerm} (hf : ¬ FixedHead f) :
    argLab f β = .nil := by
  rw [argLab_of_not_fixed hf]; simp [hβ]

lemma not_fixed_app {t u : LTerm} (ht : t ≠ .D) : ¬ FixedHead (.app t u) := by
  cases t <;> simp_all [FixedHead]

lemma _root_.SPEta.RProjectionPlus.Chain.tail_sim {β ℓh : Lab} {a b c : LTerm}
    (h : Chain β ℓh a b) (s : Sim β c b) : Chain β ℓh a c := by
  have s' : Sim β b c := (Sim.equivalence β).symm s
  rcases s' with rfl | s'
  · exact h
  · exact h.tail (.inl (.inr s')) (h.last.sim s)

lemma chainTerm_T (ℓh : Lab) (b : LTerm) : ChainTerm .T ℓh b :=
  ⟨wf_T b, by rw [argLab_T]; exact .top _⟩

/-! ## Congruences of `ChainCatchesUp` -/

/-- `ChainCatchesUp` is a congruence for application. -/
theorem chainCatchesUp_app {β ℓA ℓB : Lab} (hβ : β ≠ .T) {A A' B B' : LTerm}
    (hA : ChainCatchesUp β ℓA A A') (hB : ChainCatchesUp (argLab A β) ℓB B B')
    (cA : Coherent A) (cA' : Coherent A') (cB : Coherent B) (cB' : Coherent B') (wB' : Wf ℓA B') :
    ChainCatchesUp β .nil (.app A B) (.app A' B') := by
  obtain ⟨eA, nA, gA⟩ := hA
  have ceA := coherent_of_reflTransGen nA cA
  obtain ⟨eB, nB, gB⟩ := hB.mono cB cB' (argLab_le_reflTransGen_normStep nA)
  refine ⟨.app eA eB, (reflTransGen_map (fun w => .app w B) (fun _ _ h => .appL h) nA).trans
    (reflTransGen_map (fun w => .app eA w) (fun _ _ h => .appR h) nB), ?_⟩
  refine (Chain.appL hβ gA cA' cB' wB').trans ?_
  have g2 := Chain.appR hβ (gA.coherent cA') gA.last.1 gB cB'
  exact g2.weaken (LabLe.nil_le _)

/-- `ChainCatchesUp` in the argument of an application, with the head bound of the result. -/
theorem chainCatchesUp_appR {β ℓ : Lab} (hβ : β ≠ .T) {A B B' : LTerm} (cA : Coherent A)
    (wA : Wf β A) (hB : ChainCatchesUp (argLab A β) ℓ B B') (cB' : Coherent B') :
    ChainCatchesUp β (argLab (.app A B') β) (.app A B) (.app A B') := by
  obtain ⟨eB, nB, gB⟩ := hB
  exact ⟨.app A eB, reflTransGen_map (fun w => .app A w) (fun _ _ h => .appR h) nB,
    Chain.appR hβ cA wA gB cB'⟩

/-- `ChainCatchesUp` is a congruence for a pair `[A,B]_α` with `α ≤ β`. -/
theorem chainCatchesUp_pair {β ℓ₁ ℓ₂ : Lab} (hβ : β ≠ .T) {α : List Bool} {A A' B B' : LTerm}
    (hA : ChainCatchesUp (compLab α false β) ℓ₁ A A')
    (hB : ChainCatchesUp (compLab α true β) ℓ₂ B B')
    (c' : Coherent (.pair α A' B')) (hp : Pre α β) :
    ChainCatchesUp β .nil (.pair α A B) (.pair α A' B') := by
  obtain ⟨eA, nA, gA⟩ := hA
  obtain ⟨eB, nB, gB⟩ := hB
  refine ⟨.pair α eA eB, (reflTransGen_map (fun w => .pair α w B) (fun _ _ h => .pairL h) nA).trans
    (reflTransGen_map (fun w => .pair α eA w) (fun _ _ h => .pairR h) nB), ?_⟩
  have g1 := Chain.pairL hβ gA c' hp gB.1.1
  exact g1.trans (Chain.pairR hβ gB (g1.coherent c') hp gA.last.1)

/-- `ChainCatchesUp` under `λ`, from one fresh variable. -/
theorem chainCatchesUp_abs {β ℓ : Lab} (hβ : β ≠ .T) {t w : LTerm} {z : ℕ} (hz : z ∉ LTerm.fv t)
    (h : ChainCatchesUp β ℓ (openTerm t (.fvar z)) w) (ct : Coherent (openTerm t (.fvar z)))
    (cw : Coherent w) :
    ChainCatchesUp β .nil (.abs t) (.abs (closeRec 0 z w)) := by
  obtain ⟨e, n, g⟩ := h
  refine ⟨.abs (closeRec 0 z e), reflTransGen_normStep_abs_close hz ct.lc n, ?_⟩
  have e1 : openTerm (closeRec 0 z w) (.fvar z) = w := openTerm_close cw.lc
  have g' : Chain β ℓ (openTerm (closeRec 0 z w) (.fvar z)) e := by rw [e1]; exact g
  exact wabs_close hβ (fv_closeRec z w 0) g' (by rw [e1]; exact cw)

/-- The first term of `ChainCatchesUp` can be replaced by a `~`-related one. -/
lemma _root_.SPEta.RProjectionPlus.ChainCatchesUp.sim_left {β ℓh : Lab} {d X d' : LTerm}
    (hs : Sim β X d) (h : ChainCatchesUp β ℓh X d') :
    ChainCatchesUp β ℓh d d' := by
  obtain ⟨e, nX, g⟩ := h
  obtain ⟨e', nd, se⟩ :=
    Rewriting.exists_reflTransGen_modulo (fun a a' b => simNormComm β a a' b) hs nX
  exact ⟨e', nd, g.tail_sim ((Sim.equivalence β).symm se)⟩

/-! ## Trees of copies of a variable -/

/-- A `Wf` tree of copies of `z` is reached from `z` by a `Chain`. -/
theorem chain_fvar_xTree {z : ℕ} : ∀ {ℓt : Lab} {P : LTerm}, XTree z ℓt P → ℓt ≠ .T →
    ∀ {ℓ : Lab}, Wf ℓ P → Chain ℓ .nil (.fvar z) P := by
  intro ℓt P h
  induction h with
  | var => intro _ _ _; exact .refl (chainTerm_nil trivial)
  | tconv h1 => intro h; exact absurd h1 h
  | @pair ℓt α a b ha hb ih1 ih2 =>
    intro hℓt ℓ hw
    have h0 := compLab_ne_T_of_ne_T hℓt α false
    have h1 := compLab_ne_T_of_ne_T hℓt α true
    by_cases hℓ : ℓ = .T
    · subst hℓ
      exact .single (chainTerm_nil trivial)
          (.inl (.inr (.tpos (.fvar z) (coherent_tree (.pair ha hb) hℓt)
        (by rw [erase_tree (.pair ha hb) hℓt]; exact .refl _)))) (chainTerm_T _ _)
    have hpre : Pre α ℓ := hw.1.resolve_left hℓ
    have s1 : MoveAll ℓ (.fvar z) (.pair α (.fvar z) (.fvar z)) :=
      .inl (.inl (.inr (.root hℓ (.mk hpre (by intro γ a b h; cases h)))))
    have c1 : Chain ℓ .nil (.fvar z) (.pair α (.fvar z) (.fvar z)) :=
      .single (chainTerm_nil trivial) s1 (chainTerm_nil ⟨.inr hpre, trivial, trivial⟩)
    have g1 := Chain.pairL hℓ (ih1 h0 hw.2.1) (.pair (.refl _) (.fvar z) (.fvar z)) hpre trivial
    refine c1.trans (g1.trans (Chain.pairR hℓ (ih2 h1 hw.2.2) ?_ hpre hw.2.1))
    exact .pair (by rw [erase_tree ha h0]; exact .refl _) (coherent_tree ha h0) (.fvar z)

/-- Substituting a `Wf` tree of copies of `z` for `z` in `w` is reached from `w` by a `Chain`. -/
theorem chain_lsubst_xTree {z : ℕ} {ℓt : Lab} {P : LTerm} (hP : XTree z ℓt P) (hℓt : ℓt ≠ .T)
    (hW : Wf .nil P) : ∀ {w : LTerm}, Coherent w → ∀ {β : Lab}, Wf β w →
      Chain β (argLab w β) w (lsubst z P w) := by
  have hPA := coherent_tree hP hℓt
  have tstep : ∀ {w : LTerm}, Coherent w → Chain .T (argLab w .T) w (lsubst z P w) := by
    intro w hw
    refine .single (chainTerm_T _ _) (.inl (.inr (.tpos hw (coherent_lsubst z hPA hw) ?_)))
        (chainTerm_T _ _)
    rw [erase_lsubst, erase_tree hP hℓt, substVar_self]; exact .refl _
  intro w hw
  induction hw with
  | fvar y =>
    intro β hwf
    by_cases hβ : β = .T
    · subst hβ; exact tstep (.fvar y)
    by_cases e : y = z
    · subst e; simp only [lsubst, ite_true]
      rw [argLab_ne_T_of hβ (by simp [FixedHead])]
      exact chain_fvar_xTree hP hℓt (wf_mono hW (LabLe.nil_le _))
    · simp only [lsubst, e, ite_false]; exact .refl ⟨hwf, LabLe.refl _⟩
  | D | F | S => intro _ hwf; exact .refl ⟨hwf, LabLe.refl _⟩
  | abs L t h ih =>
    intro β hwf
    by_cases hβ : β = .T
    · subst hβ; exact tstep (.abs L t h)
    obtain ⟨y, hy⟩ := exists_notMem_finset (L ∪ LTerm.fv t ∪ LTerm.fv P ∪ {z})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    obtain ⟨⟨⟨yL, yt⟩, yP⟩, yz⟩ := hy
    have k := ih y yL (β := β) ((wf_openRec 0 y t β).2 hwf.2)
    have e : lsubst z P (openTerm t (.fvar y)) = openTerm (lsubst z P t) (.fvar y) := by
      unfold LTerm.openTerm; exact lsubst_openRec yz hPA.lc t 0
    rw [e] at k
    have := wabs_close hβ yt k (h y yL)
    rw [closeRec_openTerm_fvar (RProjection.fv_lsubst yP yt)] at this
    rw [argLab_ne_T_of hβ (by simp [FixedHead])]
    exact this
  | @app t u ht hu ih1 ih2 =>
    intro β hwf
    by_cases hβ : β = .T
    · subst hβ; exact tstep (.app ht hu)
    obtain ⟨-, wt, wu⟩ := hwf
    by_cases hD : t = .D
    · subst hD
      have := Chain.appR hβ Coherent.D trivial (ih2 (β := argLab .D β) wu) hu
      simpa [lsubst] using this
    rw [argLab_ne_T_of hβ (not_fixed_app hD)]
    have g1 := Chain.appL hβ (ih1 (β := β) wt) ht hu wu
    have g2 := Chain.appR hβ (coherent_lsubst z hPA ht) (RProjection.wf_lsubst z hW t wt)
      (ih2 (β := argLab (lsubst z P t) β) (wf_mono wu (argLab_le_lsubst z P β t))) hu
    exact g1.trans (g2.weaken (LabLe.nil_le _))
  | @pair α a b c ha hb ih1 ih2 =>
    intro β hwf
    by_cases hβ : β = .T
    · subst hβ; exact tstep (.pair c ha hb)
    rw [argLab_ne_T_of hβ (by simp [FixedHead])]
    have hpre : Pre α β := hwf.1.resolve_left hβ
    have g1 := Chain.pairL hβ (ih1 (β := compLab α false β) hwf.2.1) (.pair c ha hb) hpre hwf.2.2
    refine g1.trans (Chain.pairR hβ (ih2 (β := compLab α true β) hwf.2.2) ?_ hpre
      (RProjection.wf_lsubst z hW a hwf.2.1))
    refine .pair ?_ (coherent_lsubst z hPA ha) hb
    rw [erase_lsubst, erase_tree hP hℓt, substVar_self]; exact c

/-! ## The copy lemma -/

/-- A non-pair `w` is copied along a reduced tree `R` by a `Chain`. -/
theorem chain_lsubst_rTree {z : ℕ} {w : LTerm} (cw : Coherent w) (hnp : ∀ γ a b, w ≠ .pair γ a b) :
    ∀ {ℓ : Lab} {R : LTerm}, RTree z ℓ R → Wf ℓ w → Chain ℓ .nil w (lsubst z w R) := by
  intro ℓ R h
  induction h with
  | var => intro hw; rw [lsubst_self]; exact .refl (chainTerm_nil hw)
  | @node α a b ha _ ih1 ih2 =>
    intro hw
    have hT : Lab.fin α ≠ .T := by simp
    have w0 := wf_mono hw (labLe_snoc α false)
    have w1 := wf_mono hw (labLe_snoc α true)
    have s1 : MoveAll (.fin α) w (.pair α w w) :=
      .inl (.inl (.inr (.root hT (.mk (List.prefix_refl α) hnp))))
    have c1 : Chain (.fin α) .nil w (.pair α w w) :=
      .single (chainTerm_nil hw) s1 (chainTerm_nil ⟨.inr (List.prefix_refl α),
        by rw [compLab_of hT]; exact w0, by rw [compLab_of hT]; exact w1⟩)
    have pw : erase (lsubst z w a) = erase w := by
      rw [erase_lsubst, erase_rtree ha]; simp [SPEta.substVar]
    have k1 := ih1 w0
    have k2 := ih2 w1
    rw [← compLab_of hT] at k1 k2
    simp only [lsubst]
    have g1 := Chain.pairL hT k1 (.pair (.refl _) cw cw) (List.prefix_refl α)
      (by rw [compLab_of hT]; exact w1)
    exact c1.trans (g1.trans (Chain.pairR hT k2
      (.pair (by rw [pw]; exact .refl _) (coherent_lsubst z cw (coherent_rtree ha)) cw)
      (List.prefix_refl α) k1.last.1))

/-- **The copy lemma**: `w` copied along a reduced tree `R` meets, after `NormStepAt`, a `Chain`
from `w`. -/
theorem exists_chain_lsubst_rTree {z : ℕ} {w : LTerm} (cw : Coherent w) : ∀ (ℓ : Lab) (R : LTerm),
    RTree z ℓ R →
    ℓ ≠ .T → Wf ℓ w →
      ∃ e, ReflTransGen (NormStepAt ℓ) (lsubst z w R) e ∧ Chain ℓ .nil w e := by
  have np : ∀ {t : LTerm}, Coherent t → (∀ γ a b, t ≠ .pair γ a b) → ∀ (ℓ : Lab) (R : LTerm),
      RTree z ℓ R → ℓ ≠ .T → Wf ℓ t →
        ∃ e, ReflTransGen (NormStepAt ℓ) (lsubst z t R) e ∧ Chain ℓ .nil t e :=
    fun ct hn _ _ hR _ hw => ⟨_, .refl, chain_lsubst_rTree ct hn hR hw⟩
  induction cw with
  | fvar x => exact np (.fvar x) (by intro _ _ _ h; cases h)
  | D => exact np .D (by intro _ _ _ h; cases h)
  | F => exact np .F (by intro _ _ _ h; cases h)
  | S => exact np .S (by intro _ _ _ h; cases h)
  | abs L t h _ => exact np (.abs L t h) (by intro _ _ _ h; cases h)
  | app ht hu _ _ => exact np (.app ht hu) (by intro _ _ _ h; cases h)
  | @pair γ a b c ha hb ih1 ih2 =>
    intro ℓ R hR hT hw
    have hpre : Pre γ ℓ := hw.1.resolve_left hT
    have wa : Wf (.fin (γ ++ [false])) a := by have := hw.2.1; rwa [compLab_of hT] at this
    have wb : Wf (.fin (γ ++ [true])) b := by have := hw.2.2; rwa [compLab_of hT] at this
    have IH1 := ih1; have IH2 := ih2
    cases hR with
    | var => exact ⟨_, by rw [lsubst_self], .refl (chainTerm_nil hw)⟩
    | @node α R₀ R₁ r₀ r₁ =>
      by_cases hga : γ = α
      · subst hga
        have k₀ := collapse (a₀ := a) (a₁ := b) (k := false) r₀ (List.prefix_refl _)
        have k₁ := collapse (a₀ := a) (a₁ := b) (k := true) r₁ (List.prefix_refl _)
        simp only [Bool.false_eq_true, ite_false, ite_true] at k₀ k₁
        obtain ⟨e₀, n₀, g₀⟩ := IH1 _ _ r₀ (by simp) wa
        obtain ⟨e₁, n₁, g₁⟩ := IH2 _ _ r₁ (by simp) wb
        refine ⟨.pair γ e₀ e₁, ?_, ?_⟩
        · simp only [lsubst]
          refine (reflTransGen_normStep_pairL ?_).trans (reflTransGen_normStep_pairR ?_)
          · rw [compLab_of hT]; exact k₀.trans n₀
          · rw [compLab_of hT]; exact k₁.trans n₁
        · rw [← compLab_of hT] at g₀ g₁
          have h1 := Chain.pairL hT g₀ (.pair c ha hb) hpre hw.2.2
          exact h1.trans (Chain.pairR hT g₁ (h1.coherent (.pair c ha hb)) hpre g₀.last.1)
      · obtain ⟨k, hk₀⟩ := exists_next hpre hga
        have hk : Pre (γ ++ [k]) (.fin α) := hk₀
        have col := collapse (a₀ := a) (a₁ := b) (k := k) (.node r₀ r₁) hk
        have st : MoveAll (.fin α) (.pair γ a b) (if k then b else a) :=
          .inl (.inl (.inl (normStepAt_cancel hk a b)))
        cases k with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at col st
          obtain ⟨e, n, g⟩ := IH1 _ _ (.node r₀ r₁) hT (wf_mono wa (labLe_fin hk))
          exact ⟨e, col.trans n, .head (chainTerm_nil hw) st g⟩
        | true =>
          simp only [ite_true] at col st
          obtain ⟨e, n, g⟩ := IH2 _ _ (.node r₀ r₁) hT (wf_mono wb (labLe_fin hk))
          exact ⟨e, col.trans n, .head (chainTerm_nil hw) st g⟩

/-! ## The argument chain copied into every occurrence -/

section ArgSubst

variable {x : ℕ}

/-- The argument chain (at `<>`, all `Wf` at `<>`) lifts under substitution. A variable in head
position has its argument at `<>`, so its argument stays `Wf` whatever replaces it. -/
theorem chain_lsubst {w e : LTerm} (cw : Coherent w) (h : Chain .nil .nil w e) :
    ∀ {s : LTerm}, Coherent s → ∀ {β : Lab}, Wf β s →
      Chain β (argLab s β) (lsubst x w s) (lsubst x e s) := by
  have ce := h.coherent cw
  have cv := reflTransGen_moveAll_conv h.moveAll cw
  have ww : Wf .nil w := h.1.1
  have we : Wf .nil e := h.last.1
  have tstep : ∀ {s : LTerm}, Coherent s →
      Chain .T (argLab s .T) (lsubst x w s) (lsubst x e s) :=
    fun cs => .single (chainTerm_T _ _) (.inl (.inr (simP_T_lsubst cw ce cs cv))) (chainTerm_T _ _)
  intro s cs
  induction cs with
  | fvar y =>
    intro β hwf
    by_cases hβ : β = .T
    · subst hβ; exact tstep (.fvar y)
    by_cases hy : y = x
    · subst hy; simp only [lsubst, ite_true]
      rw [argLab_ne_T_of hβ (by simp [FixedHead])]
      exact h.mono cw (LabLe.nil_le _)
    · simp only [lsubst, hy, ite_false]; exact .refl ⟨hwf, LabLe.refl _⟩
  | D | F | S => intro _ hwf; exact .refl ⟨hwf, LabLe.refl _⟩
  | abs L t hc ih =>
    intro β hwf
    by_cases hβ : β = .T
    · subst hβ; exact tstep (.abs L t hc)
    obtain ⟨y, hy⟩ := exists_notMem_finset
      (L ∪ LTerm.fv t ∪ LTerm.fv w ∪ LTerm.fv e ∪ {x})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    obtain ⟨⟨⟨⟨yL, yt⟩, yw⟩, ye⟩, yx⟩ := hy
    have k := ih y yL (β := β) ((wf_openRec 0 y t β).2 hwf.2)
    rw [lsubst_openTerm_var yx cw.lc, lsubst_openTerm_var yx ce.lc] at k
    have co : Coherent (openTerm (lsubst x w t) (.fvar y)) := by
      rw [← lsubst_openTerm_var yx cw.lc]; exact coherent_lsubst x cw (hc y yL)
    have := wabs_close hβ (RProjection.fv_lsubst yw yt) k co
    rw [closeRec_openTerm_fvar (RProjection.fv_lsubst ye yt)] at this
    rw [argLab_ne_T_of hβ (by simp [FixedHead])]
    exact this
  | @app t u ht hu ih1 ih2 =>
    intro β hwf
    by_cases hβ : β = .T
    · subst hβ; exact tstep (.app ht hu)
    obtain ⟨-, wt, wu⟩ := hwf
    by_cases hD : t = .D
    · subst hD
      have := Chain.appR hβ Coherent.D trivial (ih2 (β := argLab .D β) wu) (coherent_lsubst x cw hu)
      rw [argLab_app_eq .D u (lsubst x w u)]
      simpa [lsubst] using this
    rw [argLab_ne_T_of hβ (not_fixed_app hD)]
    have g1 := Chain.appL hβ (ih1 (β := β) wt) (coherent_lsubst x cw ht) (coherent_lsubst x cw hu)
      (RProjection.wf_lsubst x ww u wu)
    have g2 := Chain.appR hβ (coherent_lsubst x ce ht) (RProjection.wf_lsubst x we t wt)
      (ih2 (β := argLab (lsubst x e t) β) (wf_mono wu (argLab_le_lsubst x e β t)))
      (coherent_lsubst x cw hu)
    exact g1.trans (g2.weaken (LabLe.nil_le _))
  | @pair α a b c ha hb ih1 ih2 =>
    intro β hwf
    by_cases hβ : β = .T
    · subst hβ; exact tstep (.pair c ha hb)
    rw [argLab_ne_T_of hβ (by simp [FixedHead])]
    have hpre : Pre α β := hwf.1.resolve_left hβ
    have g1 := Chain.pairL hβ (ih1 (β := compLab α false β) hwf.2.1)
      (coherent_lsubst x cw (.pair c ha hb)) hpre (RProjection.wf_lsubst x ww b hwf.2.2)
    refine g1.trans (Chain.pairR hβ (ih2 (β := compLab α true β) hwf.2.2) ?_ hpre
      (RProjection.wf_lsubst x we a hwf.2.1))
    exact .pair ((conv_lsubst_arg cw ce ha cv).symm.trans (conv_lsubst_body cw c))
      (coherent_lsubst x ce ha) (coherent_lsubst x cw hb)

end ArgSubst

/-- The argument case of the commutation with `NormStepAt`: `ChainCatchesUp .nil ℓ u' w` lifts to
`ChainCatchesUp β .nil` between the instances `t'[u']` and `t'[w]` of a body `λ t'`. -/
theorem chainCatchesUp_openTerm_arg {β : Lab} {t' u' w : LTerm} (ct : Coherent (.abs t'))
    (wt : Wf β (.abs t')) (cu : Coherent u') (cw : Coherent w) {ℓ : Lab}
    (hk : ChainCatchesUp .nil ℓ u' w) :
    ChainCatchesUp β .nil (openTerm t' u') (openTerm t' w) := by
  obtain ⟨e, nU, gW⟩ := hk
  obtain ⟨x, hx⟩ := exists_notMem_finset (LTerm.fv t')
  have cs := coherent_openTerm ct (.fvar x)
  have ws : Wf β (openTerm t' (.fvar x)) := (wf_openRec 0 x t' β).2 wt.2
  have eu : openTerm t' u' = lsubst x u' (openTerm t' (.fvar x)) := by
    unfold LTerm.openTerm; exact (lsubst_openTerm_fresh u' t' 0 hx).symm
  have ew : openTerm t' w = lsubst x w (openTerm t' (.fvar x)) := by
    unfold LTerm.openTerm; exact (lsubst_openTerm_fresh w t' 0 hx).symm
  rw [eu, ew]
  obtain ⟨E, nE, sE⟩ := reflTransGen_normStep_lsubst (x := x) cu nU cs (β := β)
  have g := chain_lsubst (x := x) cw (gW.weaken (LabLe.nil_le _)) cs ws
  exact ⟨E, nE, (g.weaken (LabLe.nil_le _)).tail_sim sE⟩

end RProjectionPlus

end SPEta
