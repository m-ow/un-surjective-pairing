import SPEta.RProjection.WfInvariant

/-!
# Trees of copies and substitution: infrastructure for the `η` cases

Infrastructure for the `η` cases of the commutation of `RProjectionPlus.SplitDev` with `NormStepAt`
(the cases themselves are `RProjectionPlus.etaN_root_case` and `RProjectionPlus.etaN_beta_case`).

In this file `~` is `Sim`/`SimP`, `[a,b]_α` is `.pair α a b`, `N*` is `ReflTransGen (NormStepAt β)`,
`η` is `EtaN`, and `can` is `Cancel`.

## Main results

* `XTree.rn_self`: renaming the variable of an `x`-tree;
* `reduceTree`: `can` brings a `Wf` tree of copies of `z` to a reduced `RTree`, uniformly in what
  replaces `z`;
* `collapse`: the leaves `[a₀,a₁]_γ` of a reduced tree below `γ ++ [k]` are contracted by `can`;
* `catchesUp_T_tree`: at `.T`, an argument reaches a tree of its copies by one `SimP` step;
* `reflTransGen_normStep_lsubst`: `N*` of the argument lifts under substitution, up to a final `~`;
* `reflTransGen_normStep_subst`: `N*` of the term lifts under substitution, up to a final `~`.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace RProjection

open LabTerm LTerm LabSys LabRename RProjection Relation

/-! ## Free variables -/

lemma rn_not_fv {z y : ℕ} : ∀ {t : LTerm}, z ∉ LTerm.fv t → rn z y t = t
  | .bvar _, _ => rfl
  | .fvar w, h => by
    have : w ≠ z := by simpa [LTerm.fv, eq_comm] using h
    simp [rn, this]
  | .abs t, h => by simp only [rn, rn_not_fv (t := t) (by simpa [LTerm.fv] using h)]
  | .app t u, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at h
    simp only [rn, rn_not_fv h.1, rn_not_fv h.2]
  | .D, _ | .F, _ | .S, _ => rfl
  | .pair _ a b, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at h
    simp only [rn, rn_not_fv h.1, rn_not_fv h.2]

lemma fv_openRec_term {x : ℕ} {u : LTerm} (hu : x ∉ LTerm.fv u) :
    ∀ (t : LTerm) (k : ℕ), x ∉ LTerm.fv t → x ∉ LTerm.fv (LTerm.openRec k u t)
  | .bvar i, k, _ => by unfold LTerm.openRec; split_ifs <;> simp_all [LTerm.fv]
  | .fvar _, _, h => h
  | .abs t, k, h => fv_openRec_term hu t (k + 1) h
  | .app t v, k, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at h
    simp only [LTerm.openRec, LTerm.fv, Finset.mem_union, not_or]
    exact ⟨fv_openRec_term hu t k h.1, fv_openRec_term hu v k h.2⟩
  | .D, _, h | .F, _, h | .S, _, h => h
  | .pair _ a b, k, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at h
    simp only [LTerm.openRec, LTerm.fv, Finset.mem_union, not_or]
    exact ⟨fv_openRec_term hu a k h.1, fv_openRec_term hu b k h.2⟩

lemma fv_closeRec_sub {x z : ℕ} : ∀ (t : LTerm) (k : ℕ), x ∉ LTerm.fv t →
    x ∉ LTerm.fv (LabRename.closeRec k z t)
  | .bvar _, _, h => h
  | .fvar w, k, h => by
    by_cases e : w = z
    · simp [LabRename.closeRec, e, LTerm.fv]
    · simpa [LabRename.closeRec, e] using h
  | .abs t, k, h => fv_closeRec_sub t (k + 1) h
  | .app t u, k, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at h
    simp only [LabRename.closeRec, LTerm.fv, Finset.mem_union, not_or]
    exact ⟨fv_closeRec_sub t k h.1, fv_closeRec_sub u k h.2⟩
  | .D, _, h | .F, _, h | .S, _, h => h
  | .pair _ a b, k, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at h
    simp only [LabRename.closeRec, LTerm.fv, Finset.mem_union, not_or]
    exact ⟨fv_closeRec_sub a k h.1, fv_closeRec_sub b k h.2⟩

/-- Closing `z` after a step under a fresh `z`: no free variable is added. -/
lemma fv_close_of_openTerm {x z : ℕ} {t w : LTerm} (hx : x ∉ LTerm.fv t)
    (h : x ≠ z → x ∉ LTerm.fv (openTerm t (.fvar z)) → x ∉ LTerm.fv w) :
    x ∉ LTerm.fv (LabRename.closeRec 0 z w) := by
  by_cases e : x = z
  · subst e; exact fv_closeRec x w 0
  · exact fv_closeRec_sub w 0 (h e (LTerm.notMem_fv_openRec_fvar z t 0 x hx e))

/-- `Sim` relates terms with convertible erasures. -/
lemma Sim.conv_erase {β : Lab} {a b : LTerm} (h : Sim β a b) : Conv (erase a) (erase b) := by
  rcases h with rfl | h
  · exact .refl _
  · exact h.conv

/-! ## `x`-trees: renaming -/

/-- Renaming the variable of an `x`-tree. -/
lemma XTree.rn_self {z y : ℕ} {ℓ : Lab} {m : LTerm} (h : XTree z ℓ m) :
    XTree y ℓ (rn z y m) := by
  induction h with
  | var => simp only [rn, ite_true]; exact .var
  | tconv h1 h2 h3 =>
    refine .tconv h1 (rn_lc z y h2) ?_
    rw [erase_rn]
    have := LRSystem.Conv.substVar_of_lc z (s := .fvar y) (.fvar y) h3
    simpa [SPEta.substVar] using this
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2

/-! ## `x`-trees away from `.T` -/

lemma erase_tree {z : ℕ} {ℓ : Lab} {P : LTerm} (h : XTree z ℓ P) (hℓ : ℓ ≠ .T) :
    erase P = .fvar z := by
  induction h with
  | var => rfl
  | tconv h1 => exact absurd h1 hℓ
  | @pair ℓ α a b _ _ ih1 _ => exact ih1 (compLab_ne_T_of_ne_T hℓ α false)

lemma coherent_tree {z : ℕ} {ℓ : Lab} {P : LTerm} (h : XTree z ℓ P) (hℓ : ℓ ≠ .T) : Coherent P := by
  induction h with
  | var => exact .fvar _
  | tconv h1 => exact absurd h1 hℓ
  | @pair ℓ α a b ha hb ih1 ih2 =>
    have h0 := compLab_ne_T_of_ne_T hℓ α false
    have h1 := compLab_ne_T_of_ne_T hℓ α true
    exact .pair (by rw [erase_tree ha h0, erase_tree hb h1]; exact .refl _) (ih1 h0) (ih2 h1)

lemma xTree_app_false {x : ℕ} {ℓ : Lab} {a b : LTerm} (h : XTree x ℓ (.app a b))
    (hℓ : ℓ ≠ .T) : False := by
  cases h with
  | tconv h1 => exact hℓ h1

lemma substVar_self (z : ℕ) : ∀ t : PreTerm, SPEta.substVar z (.fvar z) t = t
  | .bvar _ => rfl
  | .fvar y => by by_cases h : y = z <;> simp [SPEta.substVar, h]
  | .abs t => by simp [SPEta.substVar, substVar_self z t]
  | .app t u => by simp [SPEta.substVar, substVar_self z t, substVar_self z u]
  | .D | .F | .S => rfl

/-! ## Copying an argument along a tree

A tree of copies of `z` is first brought to *reduced* form by `can` (no node is a `can`-redex). An
argument `w` is then copied along it (`RProjectionPlus.exists_chain_lsubst_rTree`): by `DupStep`
when `w` is not a pair; when `w = [a,b]_γ`, by `can` on the leaves (`collapse`) and induction on
the components. -/

/-- A tree of copies of `z` in which each node `[_,_]_α` sits exactly at the label `α`. -/
inductive RTree (z : ℕ) : Lab → LTerm → Prop where
  | var {ℓ : Lab} : RTree z ℓ (.fvar z)
  | node {α : List Bool} {a b : LTerm} : RTree z (.fin (α ++ [false])) a →
      RTree z (.fin (α ++ [true])) b → RTree z (.fin α) (.pair α a b)

lemma erase_rtree {z : ℕ} {ℓ : Lab} {R : LTerm} (h : RTree z ℓ R) : erase R = .fvar z := by
  induction h with
  | var => rfl
  | node _ _ ih _ => exact ih

lemma coherent_rtree {z : ℕ} {ℓ : Lab} {R : LTerm} (h : RTree z ℓ R) : Coherent R := by
  induction h with
  | var => exact .fvar _
  | node ha hb ih1 ih2 =>
    exact .pair (by rw [erase_rtree ha, erase_rtree hb]; exact .refl _) ih1 ih2

lemma labLe_fin {α : List Bool} {ℓ : Lab} (h : Pre α ℓ) : LabLe (.fin α) ℓ := by
  by_cases hT : ℓ = .T
  · exact .inl hT
  · exact .inr ⟨by simp, fun δ hδ => pre_of_prefix hδ h⟩

lemma exists_next {γ α : List Bool} (h : γ <+: α) (hne : γ ≠ α) : ∃ k, γ ++ [k] <+: α := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at hne
  | cons k t => exact ⟨k, t, by simp⟩

lemma normStepAt_cancel {ℓ : Lab} {α : List Bool} {i : Bool} (hi : Pre (α ++ [i]) ℓ)
    (a₀ a₁ : LTerm) :
    NormStepAt ℓ (.pair α a₀ a₁) (if i then a₁ else a₀) :=
  .root (ne_T_of_pre hi) (.inl (.inl (.mk i hi)))

lemma lsubst_self (z : ℕ) (w : LTerm) : lsubst z w (.fvar z) = w := by simp [lsubst]

lemma reflTransGen_normStep_pairL {ℓ : Lab} {α : List Bool} {a a' b : LTerm}
    (h : ReflTransGen (NormStepAt (compLab α false ℓ)) a a') :
    ReflTransGen (NormStepAt ℓ) (.pair α a b) (.pair α a' b) :=
  reflTransGen_map (fun x => .pair α x b) (fun _ _ h => .pairL h) h

lemma reflTransGen_normStep_pairR {ℓ : Lab} {α : List Bool} {a b b' : LTerm}
    (h : ReflTransGen (NormStepAt (compLab α true ℓ)) b b') :
    ReflTransGen (NormStepAt ℓ) (.pair α a b) (.pair α a b') :=
  reflTransGen_map (fun x => .pair α a x) (fun _ _ h => .pairR h) h

/-- `can` brings a `Wf` tree of copies of `z` to a reduced `RTree`, uniformly in what replaces `z`.
-/
theorem reduceTree {z : ℕ} {ℓ : Lab} {P : LTerm} (hP : XTree z ℓ P) :
    ∀ {ℓ' : Lab}, LabLe ℓ ℓ' → ℓ' ≠ .T → Wf ℓ' P →
      ∃ R, RTree z ℓ' R ∧ ∀ w, ReflTransGen (NormStepAt ℓ') (lsubst z w P) (lsubst z w R) := by
  induction hP with
  | var => intro ℓ' _ _ _; exact ⟨_, .var, fun _ => .refl⟩
  | tconv h1 =>
    intro ℓ' hle hT _
    subst h1
    rcases hle with h | h
    · exact absurd h hT
    · exact absurd rfl h.1
  | @pair ℓ α a b _ _ ih1 ih2 =>
    intro ℓ' hle hT hw
    have hℓ : ℓ ≠ .T := hle.ne_T hT
    have hpre : Pre α ℓ' := hw.1.resolve_left hT
    have w0 : Wf (.fin (α ++ [false])) a := by have := hw.2.1; rwa [compLab_of hT] at this
    have w1 : Wf (.fin (α ++ [true])) b := by have := hw.2.2; rwa [compLab_of hT] at this
    rw [compLab_of hℓ] at ih1 ih2
    by_cases hc : ∃ i, Pre (α ++ [i]) ℓ'
    · obtain ⟨i, hi⟩ := hc
      cases i with
      | false =>
        obtain ⟨R, hR, hr⟩ := ih1 (labLe_fin hi) hT (wf_mono w0 (labLe_fin hi))
        refine ⟨R, hR, fun w => .head ?_ (hr w)⟩
        simp only [lsubst]
        simpa using normStepAt_cancel hi (lsubst z w a) (lsubst z w b)
      | true =>
        obtain ⟨R, hR, hr⟩ := ih2 (labLe_fin hi) hT (wf_mono w1 (labLe_fin hi))
        refine ⟨R, hR, fun w => .head ?_ (hr w)⟩
        simp only [lsubst]
        simpa using normStepAt_cancel hi (lsubst z w a) (lsubst z w b)
    · obtain rfl := pre_label hpre hc
      obtain ⟨R₀, hR₀, hr₀⟩ := ih1 (LabLe.refl _) (by simp) w0
      obtain ⟨R₁, hR₁, hr₁⟩ := ih2 (LabLe.refl _) (by simp) w1
      refine ⟨.pair α R₀ R₁, .node hR₀ hR₁, fun w => ?_⟩
      simp only [lsubst]
      refine (reflTransGen_normStep_pairL ?_).trans (reflTransGen_normStep_pairR ?_)
      · rw [compLab_of hT]; exact hr₀ w
      · rw [compLab_of hT]; exact hr₁ w

/-- The leaves `[a₀,a₁]_γ` of a reduced tree below `γ ++ [k]` are contracted by `can` to `a_k`. -/
theorem collapse {z : ℕ} {γ : List Bool} {a₀ a₁ : LTerm} {k : Bool} :
    ∀ {ℓ : Lab} {R : LTerm}, RTree z ℓ R → Pre (γ ++ [k]) ℓ →
      ReflTransGen (NormStepAt ℓ) (lsubst z (.pair γ a₀ a₁) R)
        (lsubst z (if k then a₁ else a₀) R) := by
  intro ℓ R h
  induction h with
  | var => intro hk; rw [lsubst_self, lsubst_self]; exact .single (normStepAt_cancel hk _ _)
  | @node α a b _ _ ih1 ih2 =>
    intro hk
    have hT : Lab.fin α ≠ .T := by simp
    simp only [lsubst]
    refine (reflTransGen_normStep_pairL ?_).trans (reflTransGen_normStep_pairR ?_)
    · rw [compLab_of hT]; exact ih1 (List.IsPrefix.trans hk (List.prefix_append _ _))
    · rw [compLab_of hT]; exact ih2 (List.IsPrefix.trans hk (List.prefix_append _ _))

/-! ## Trees of copies at `.T` -/

lemma lsubst_not_fv {z : ℕ} {u : LTerm} : ∀ {t : LTerm}, z ∉ LTerm.fv t → lsubst z u t = t
  | .bvar _, _ => rfl
  | .fvar w, h => by
    have : w ≠ z := by rintro rfl; simp [LTerm.fv] at h
    simp [lsubst, this]
  | .abs t, h => by simp only [lsubst]; rw [lsubst_not_fv (t := t) h]
  | .app t v, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at h
    simp only [lsubst]; rw [lsubst_not_fv h.1, lsubst_not_fv h.2]
  | .D, _ | .F, _ | .S, _ => rfl
  | .pair _ a b, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at h
    simp only [lsubst]; rw [lsubst_not_fv h.1, lsubst_not_fv h.2]

/-- At `.T`, `w` reaches a tree of copies of `w` by one `SimP.tpos` step: `CatchesUp` with the tree
as the `NormStepAt` side. -/
lemma catchesUp_T_tree {z : ℕ} {B w : LTerm} (hB : XTree z .T B) (cB : Coherent B)
    (cw : Coherent w) :
    CatchesUp .T (lsubst z w B) w := by
  refine ⟨lsubst z w B, .refl, .single (.inl (.inr (.tpos cw (coherent_lsubst z cw cB) ?_)))⟩
  rw [erase_lsubst]
  have := LRSystem.Conv.substVar_of_lc z (erase_lc cw.lc) (XTree.conv_erase hB)
  have e : SPEta.substVar z (erase w) (.fvar z) = erase w := by simp [SPEta.substVar]
  rw [e] at this; exact this.symm

/-! ## `NormStepAt` paths of the argument under substitution -/

section ArgSubst

variable {x : ℕ}

lemma conv_lsubst_arg {w e t : LTerm} (cw : Coherent w) (ce : Coherent e) (ct : Coherent t)
    (h : Conv (erase w) (erase e)) : Conv (erase (lsubst x w t)) (erase (lsubst x e t)) := by
  rw [erase_lsubst, erase_lsubst]
  exact Conv.substVar x (erase_lc cw.lc) (erase_lc ce.lc) h (erase_lc ct.lc)

lemma conv_lsubst_body {w a b : LTerm} (cw : Coherent w) (h : Conv (erase a) (erase b)) :
    Conv (erase (lsubst x w a)) (erase (lsubst x w b)) := by
  rw [erase_lsubst, erase_lsubst]
  exact LRSystem.Conv.substVar_of_lc x (erase_lc cw.lc) h

lemma simP_T_lsubst {w e t : LTerm} (cw : Coherent w) (ce : Coherent e) (ct : Coherent t)
    (h : Conv (erase w) (erase e)) : SimP .T (lsubst x w t) (lsubst x e t) :=
  .tpos (coherent_lsubst x cw ct) (coherent_lsubst x ce ct) (conv_lsubst_arg cw ce ct h)

lemma lsubst_openTerm_var {w t : LTerm} {y : ℕ} (hyx : y ≠ x) (hw : w.lc) :
    lsubst x w (openTerm t (.fvar y)) = openTerm (lsubst x w t) (.fvar y) := by
  unfold LTerm.openTerm; exact lsubst_openRec hyx hw t 0

/-- `N*` of the argument (at `.nil`) lifts under substitution, at any label, up to a final `~`. -/
theorem reflTransGen_normStep_lsubst {u e : LTerm} (cu : Coherent u)
    (h : ReflTransGen (NormStepAt .nil) u e) :
    ∀ {s : LTerm}, Coherent s → ∀ {β : Lab},
      ∃ E, ReflTransGen (NormStepAt β) (lsubst x u s) E ∧ Sim β E (lsubst x e s) := by
  have ce := coherent_of_reflTransGen h cu
  have cv := conv_reflTransGen_normStep cu h
  have tcase : ∀ {s : LTerm}, Coherent s →
      ∃ E, ReflTransGen (NormStepAt .T) (lsubst x u s) E ∧ Sim .T E (lsubst x e s) :=
    fun cs => ⟨_, .refl, .inr (simP_T_lsubst cu ce cs cv)⟩
  intro s cs
  induction cs with
  | fvar y =>
    intro β
    by_cases hy : y = x
    · subst hy; simp only [lsubst, ite_true]; exact reflTransGen_normStep_mono h cu (LabLe.nil_le _)
    · simp only [lsubst, hy, ite_false]; exact ⟨_, .refl, .inl rfl⟩
  | D | F | S => intro _; exact ⟨_, .refl, .inl rfl⟩
  | abs L t hc ih =>
    intro β
    by_cases hβ : β = .T
    · subst hβ; exact tcase (.abs L t hc)
    obtain ⟨y, hy⟩ := exists_notMem_finset
      (L ∪ LTerm.fv t ∪ LTerm.fv u ∪ LTerm.fv e ∪ {x})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    obtain ⟨⟨⟨⟨yL, yt⟩, yu⟩, ye⟩, yx⟩ := hy
    obtain ⟨E₀, n₀, s₀⟩ := ih y yL (β := β)
    rw [lsubst_openTerm_var yx cu.lc] at n₀
    rw [lsubst_openTerm_var yx ce.lc] at s₀
    have co : Coherent (openTerm (lsubst x u t) (.fvar y)) := by
      rw [← lsubst_openTerm_var yx cu.lc]; exact coherent_lsubst x cu (hc y yL)
    have coe : Coherent (openTerm (lsubst x e t) (.fvar y)) := by
      rw [← lsubst_openTerm_var yx ce.lc]; exact coherent_lsubst x ce (hc y yL)
    refine ⟨_, reflTransGen_normStep_abs_close (RProjection.fv_lsubst yu yt) co.lc n₀, .inr ?_⟩
    have := simP_abs_close (z := y) hβ (coherent_of_reflTransGen n₀ co) coe.lc s₀
    rwa [closeRec_openTerm_fvar (RProjection.fv_lsubst ye yt)] at this
  | @app t v ht hv ih1 ih2 =>
    intro β
    by_cases hβ : β = .T
    · subst hβ; exact tcase (.app ht hv)
    obtain ⟨E₁, n₁, s₁⟩ := ih1 (β := β)
    have cE₁ := coherent_of_reflTransGen n₁ (coherent_lsubst x cu ht)
    obtain ⟨E₂, n₂, s₂⟩ := ih2 (β := argLab E₁ β)
    have cE₂ := coherent_of_reflTransGen n₂ (coherent_lsubst x cu hv)
    refine ⟨.app E₁ E₂, ?_, .inr (.app hβ (Sim.toSimP s₁ cE₁)
      (Sim.toSimP s₂ cE₂))⟩
    exact (reflTransGen_map (fun a => .app a (lsubst x u v)) (fun _ _ h => .appL h) n₁).trans
      (reflTransGen_map (fun b => .app E₁ b) (fun _ _ h => .appR h) n₂)
  | @pair α a b c ha hb ih1 ih2 =>
    intro β
    by_cases hβ : β = .T
    · subst hβ; exact tcase (.pair c ha hb)
    obtain ⟨E₁, n₁, s₁⟩ := ih1 (β := compLab α false β)
    obtain ⟨E₂, n₂, s₂⟩ := ih2 (β := compLab α true β)
    have cA := coherent_lsubst x cu ha
    have cB := coherent_lsubst x cu hb
    have cE : Coherent (.pair α E₁ E₂) :=
      .pair ((conv_reflTransGen_normStep cA n₁).symm.trans
          ((conv_lsubst_body cu c).trans (conv_reflTransGen_normStep cB n₂)))
        (coherent_of_reflTransGen n₁ cA) (coherent_of_reflTransGen n₂ cB)
    refine ⟨.pair α E₁ E₂, (reflTransGen_normStep_pairL n₁).trans
        (reflTransGen_normStep_pairR n₂), .inr ?_⟩
    exact simP_pair hβ cE (coherent_lsubst x ce (.pair c ha hb))
      (Sim.toSimP s₁ (coherent_of_reflTransGen n₁ cA))
          (Sim.toSimP s₂ (coherent_of_reflTransGen n₂ cB))

end ArgSubst

/-! ## `NormStepAt` paths of the term under substitution -/

section BodySubst

variable {z : ℕ} {u : LTerm}

/-- `N*` at `β` under `lsubst z u`: `N*` up to a final `~`. -/
theorem reflTransGen_normStep_subst (cu : Coherent u) {β : Lab} {d e : LTerm}
    (h : ReflTransGen (NormStepAt β) d e)
    (hd : Coherent d) :
    ∃ E, ReflTransGen (NormStepAt β) (lsubst z u d) E ∧ Sim β E (lsubst z u e) := by
  induction h with
  | refl => exact ⟨_, .refl, .inl rfl⟩
  | @tail b c hb hbc ih =>
    obtain ⟨e₁, h₁, hs⟩ := ih
    obtain ⟨g, hg, hgs⟩ :=
      RProjection.normStep_subLift (z := z) cu hbc (coherent_of_reflTransGen hb hd) (LabLe.refl β)
    obtain ⟨g₁, hg₁, hgs₁⟩ : ∃ g₁, ReflGen (NormStepAt β) e₁ g₁ ∧ Sim β g₁ g := by
      cases hg with
      | refl => exact ⟨e₁, .refl, hs⟩
      | single hst =>
        obtain ⟨g₁, h1, h2⟩ := simNormComm β _ e₁ g ((Sim.equivalence β).symm hs) hst
        exact ⟨g₁, .single h1, (Sim.equivalence β).symm h2⟩
    refine ⟨g₁, ?_, (Sim.equivalence β).trans hgs₁ hgs⟩
    cases hg₁ with
    | refl => exact h₁
    | single h => exact h₁.tail h

end BodySubst

end RProjection

end SPEta
