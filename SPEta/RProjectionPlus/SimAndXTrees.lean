import SPEta.RProjectionPlus.RawPHelpers

/-!
# `SimP` against `SplitDev`, `x`-trees, and the vacuous `η` cases

Every lemma of `RProjectionPlus` is uniform in the parameter `sp` of `RProjectionPlus.SplitDev`: a
split node of the result is only ever built in the branch of the same split rule, from its
hypothesis `sq : sp = true`. So the commutation for `LabSys.Par` is the instance `sp := false`
(`RProjectionPlus.par_normPath`).

In this file `~` is `Sim`/`SimP`, `≈` is `Conv` between erasures, `[a,b]_α` is `.pair α a b`, `η` is
`EtaN`, and `π`, `π₀`, `π₁` are the constants `.D`, `.F`, `.S` (`π_b` is `prj b`).

## Main results

* `simP_parSplit`: a `SimP` step commutes with `SplitDev`, uniformly in the tag and in `sp` (at `sp
  := true` it is used by `ParPlus.devNorm_sim`); `parSplit_sim_of_simP` is the `ParSplit` form at
  `.nil`;
* `SplitDev.pair_left` and other inversions;
* `xTree_parSplit_eq`, `xTree_parSplit`: `x`-trees under `ParSplit`;
* `no_xTree_prj`, `no_xTree_r`, `SplitDev.not_etaN_l`, `eta_dev_false`: `η` against a split or base
  node is vacuous.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace RProjectionPlus

variable {sp : Bool}

open LabTerm LTerm LabSys LabRename Relation RProjectionPlus RProjection

/-! ## Inversions -/

lemma _root_.SPEta.RProjectionPlus.SplitDev.pair_left {m : Tag} {β : Lab} {α : List Bool}
    {a b w : LTerm} (h : SplitDev sp m β (.pair α a b) w) (hβ : β ≠ .T) :
    m = .tm ∧ ∃ a' b', w = .pair α a' b' ∧ Conv (erase a) (erase b) ∧
      Conv (erase a') (erase b') ∧ ParSplit sp (compLab α false β) a a' ∧
      ParSplit sp (compLab α true β) b b' := by
  cases h with
  | tpos => exact absurd rfl hβ
  | pair _ c1 c2 h1 h2 => exact ⟨rfl, _, _, rfl, c1, c2, h1, h2⟩
  | dev hm h' => cases h' <;> exact absurd rfl hm

/-! ## `x`-trees under `ParSplit` -/

/-- Away from `.T`, an `x`-tree only develops to itself. -/
lemma xTree_parSplit_eq {x : ℕ} {ℓ : Lab} {m : LTerm} (h : XTree x ℓ m) (hℓ : ℓ ≠ .T) :
    ∀ {m' : LTerm}, ParSplit sp ℓ m m' → m' = m := by
  induction h with
  | var =>
    intro m' hp
    cases hp with
    | tpos => exact absurd rfl hℓ
    | fvar => rfl
    | dev hm h' => cases h' <;> exact absurd rfl hm
  | tconv h1 => exact absurd h1 hℓ
  | @pair ℓ α a b _ _ ih1 ih2 =>
    intro m' hp
    obtain ⟨-, a', b', rfl, -, -, k1, k2⟩ := hp.pair_left hℓ
    rw [ih1 (compLab_ne_T_of_ne_T hℓ α false) k1, ih2 (compLab_ne_T_of_ne_T hℓ α true) k2]

/-- `ParSplit` maps `x`-trees to `x`-trees. -/
lemma xTree_parSplit {x : ℕ} {ℓ : Lab} {m m' : LTerm} (h : XTree x ℓ m) (hp : ParSplit sp ℓ m m') :
    XTree x ℓ m' := by
  by_cases hT : ℓ = .T
  · subst hT
    exact .tconv rfl hp.coherent.2.lc (hp.conv.symm.trans (XTree.conv_erase h))
  · rw [xTree_parSplit_eq h hT hp]; exact h

/-! ## The vacuous `η` cases -/

/-- A `π_b`-development never has an `x`-tree argument away from `.T` (its leaves are `π t u`). -/
theorem no_xTree_prj (b : Bool) {m : Tag} {β : Lab} {M R : LTerm} (h : SplitDev sp m β M R) :
    m = RProjectionPlus.prjTag b → ∀ {P : LTerm}, M = .app (RProjectionPlus.prj b) P →
      ∀ {z : ℕ} {ℓ : Lab}, ℓ ≠ .T → XTree z ℓ P → False := by
  induction h with
  | fbase | sbase =>
    intro _ P hM z ℓ hℓ ht
    obtain rfl := (LTerm.app.inj hM).2
    exact xTree_app_false ht hℓ
  | fsplit sq _ _ _ _ ih0 _ | ssplit sq _ _ _ _ ih0 _ =>
    intro hm P hM z ℓ hℓ ht
    obtain rfl := (LTerm.app.inj hM).2
    cases ht with
    | tconv h1 => exact hℓ h1
    | pair t0 _ =>
      exact ih0 hm (by rw [(LTerm.app.inj hM).1]) (compLab_ne_T_of_ne_T hℓ _ false) t0
  | _ => intro hm; cases b <;> cases hm

/-- An `r`-development `π y P` never has an `x`-tree argument `P` away from `.T`. -/
theorem no_xTree_r {m : Tag} {β : Lab} {M R : LTerm} (h : SplitDev sp m β M R) :
    m = .r → ∀ {y P : LTerm}, M = .app (.app .D y) P → ∀ {z : ℕ} {ℓ : Lab}, ℓ ≠ .T →
      XTree z ℓ P → False := by
  induction h with
  | rbase =>
    intro _ y P hM z ℓ hℓ ht
    obtain rfl := (LTerm.app.inj hM).2
    exact xTree_app_false ht hℓ
  | rsplit sq _ _ _ _ _ ih0 _ =>
    intro _ y P hM z ℓ hℓ ht
    obtain ⟨hM1, rfl⟩ := LTerm.app.inj hM
    obtain rfl := (LTerm.app.inj hM1).2
    cases ht with
    | tconv h1 => exact hℓ h1
    | pair t0 _ =>
      exact ih0 rfl rfl (compLab_ne_T_of_ne_T hℓ _ false) t0
  | _ => intro hm; cases hm

lemma argLab_appD_T {β : Lab} (hβ : β ≠ .T) (hh : β.head = some false) (X : LTerm) :
    argLab (.app .D X) β = .T := by
  show β.piSnd = .T
  rw [piSnd_head hβ hh]; rfl

lemma argLab_D_tail {β : Lab} (hβ : β ≠ .T) (hh : β.head = some false) :
    argLab .D β = β.tail := by
  show β.piFst = β.tail
  rw [piFst_head hβ hh]; rfl

lemma argLab_D_T {β : Lab} (hβ : β ≠ .T) (hh : β.head = some true) : argLab .D β = .T := by
  show β.piFst = .T
  rw [piFst_head hβ hh]; rfl

lemma argLab_appD_tail {β : Lab} (hβ : β ≠ .T) (hh : β.head = some true) (X : LTerm) :
    argLab (.app .D X) β = β.tail := by
  show β.piSnd = β.tail
  rw [piSnd_head hβ hh]; rfl

lemma lc_app_D_pair_left {γ : List Bool} {P₀ P₁ : LTerm} (h : (LTerm.app .D (.pair γ P₀ P₁)).lc) :
    (LTerm.app .D P₀).lc := by
  cases h with
  | app _ h2 => cases h2 with
    | pair _ h0 _ => exact .app .D h0

/-- An `η`-redex `λz.(π P y)` with `π P y` an `l`-development does not exist: every leaf `π(π₀x_j)y`
needs `π₁x_j ≈ y ≈ z`, while `x_j ~ x_j'` with `z ∉ x_j'`. -/
theorem SplitDev.not_etaN_l {m : Tag} {β : Lab} {M R : LTerm} (h : SplitDev sp m β M R) :
    m = .l → ∀ {P y n : LTerm} {z : ℕ}, M = .app (.app .D P) y → z ∉ LTerm.fv n → n.lc →
      Sim β (.app .D P) n → Conv (erase y) (.fvar z) → False := by
  induction h with
  | @lbase β x x' y hβ hh hy hc _ _ =>
    intro _ P y' n z hM zn hnl hs hcy
    obtain ⟨hM1, rfl⟩ := LTerm.app.inj hM
    obtain rfl := (LTerm.app.inj hM1).2
    have hY : XTree z (argLab (.app .D (.app .F x)) β) y :=
      .tconv (argLab_appD_T hβ hh _) hy.lc hcy
    exact RProjection.no_eta_l hβ hh zn hnl hs hY hc
  | @lsplit β γ y P₀ P₁ R₀ R₁ sq hβ hh c h0 h1 ih0 ih1 =>
    intro _ P y' n z hM zn hnl hs hcy
    obtain ⟨hM1, rfl⟩ := LTerm.app.inj hM
    obtain rfl := (LTerm.app.inj hM1).2
    have hlab : ∀ j : Bool, argLab .D (.fin (false :: γ ++ [j])) = .fin (γ ++ [j]) := by
      intro j; simp [argLab, Lab.piFst, Lab.head, Lab.tail]
    rcases hs with rfl | hs
    · refine ih0 rfl rfl (n := .app .D P₀) (fun hm => zn ?_) (lc_app_D_pair_left hnl) (.inl rfl) hcy
      simp only [LTerm.fv, Finset.mem_union] at hm ⊢; simp_all
    · obtain ⟨g, K, rfl, kg, kK⟩ := hs.app_left hβ
      obtain rfl := kg.D_left hβ
      have hD : argLab .D β ≠ .T := by rw [argLab_D_tail hβ hh]; exact Lab.tail_ne_T hβ
      obtain ⟨Q₀, Q₁, rfl, -, -, k0, -⟩ := kK.pair_left hD
      rw [compLab_of hD] at k0
      refine ih0 rfl rfl (n := .app .D Q₀) (fun hm => zn ?_)
        (lc_app_D_pair_left hnl) ?_ hcy
      · simp only [LTerm.fv, Finset.mem_union] at hm ⊢; simp_all
      · exact .inr (.app (by simp) (.D (by simp)) (by rw [hlab]; exact k0))
  | _ => intro hm; cases hm

/-- `η` against a split or base node is vacuous (the body of an `η`-redex is never the source of a
non-`tm` derivation). -/
theorem eta_dev_false {m : Tag} (hm : m ≠ .tm) {β : Lab} {A B q n : LTerm} {z : ℕ}
    (h : SplitDev sp m β (.app A B) q) (htree : XTree z (argLab A β) B) (hs : Sim β A n)
    (zn : z ∉ LTerm.fv n) (hnl : n.lc) : False := by
  have hβ := h.ne_T hm
  cases m with
  | tm => exact hm rfl
  | f =>
    obtain ⟨P, hP⟩ := h.f_inv
    obtain ⟨rfl, rfl⟩ := LTerm.app.inj hP
    exact no_xTree_prj false h rfl rfl (Lab.cons_ne_T false hβ) htree
  | s =>
    obtain ⟨P, hP⟩ := h.s_inv
    obtain ⟨rfl, rfl⟩ := LTerm.app.inj hP
    exact no_xTree_prj true h rfl rfl (Lab.cons_ne_T true hβ) htree
  | l =>
    obtain ⟨P, y, hP, hh⟩ := h.l_inv
    obtain ⟨rfl, rfl⟩ := LTerm.app.inj hP
    rw [argLab_appD_T hβ hh] at htree
    exact SplitDev.not_etaN_l h rfl rfl zn hnl hs (XTree.conv_erase htree)
  | r =>
    obtain ⟨y, P, hP, hh⟩ := h.r_inv
    obtain ⟨rfl, rfl⟩ := LTerm.app.inj hP
    rw [argLab_appD_tail hβ hh] at htree
    exact no_xTree_r h rfl rfl (Lab.tail_ne_T hβ) htree

/-! ## `SimP` commutes with `SplitDev` (uniform in the tag and in `sp`) -/

/-- The result of developing `a'` alongside `SplitDev sp m β a c` with `a ~ a'`: a development `c'`
of `a'` with `c ~ c'` and no new free variables. -/
def SimSplitResult (sp : Bool) (m : Tag) (β : Lab) (a' c : LTerm) : Prop :=
  ∃ c', SplitDev sp m β a' c' ∧ Sim β c c' ∧ ∀ x, x ∉ LTerm.fv a' → x ∉ LTerm.fv c'

lemma pair_sim {β : Lab} (hβ : β ≠ .T) {α : List Bool} {R₀ R₁ c₀ c₁ : LTerm}
    (cR : Coherent (.pair α R₀ R₁)) (cc : Coherent (.pair α c₀ c₁))
    (s0 : Sim (.fin (α ++ [false])) R₀ c₀) (s1 : Sim (.fin (α ++ [true])) R₁ c₁) :
    Sim β (.pair α R₀ R₁) (.pair α c₀ c₁) := by
  refine .inr (simP_pair hβ cR cc ?_ ?_)
  · rw [compLab_of hβ]; exact Sim.toSimP s0 cR.pair_inv.2.1
  · rw [compLab_of hβ]; exact Sim.toSimP s1 cR.pair_inv.2.2

lemma _root_.SPEta.LabSys.SimP.prj_left (b : Bool) {β : Lab} {w : LTerm} (h : SimP β (prj b) w)
    (hβ : β ≠ .T) : w = prj b := by
  cases b
  exacts [h.F_left hβ, h.S_left hβ]

lemma _root_.SPEta.LabSys.SimP.prj (b : Bool) {β : Lab} (hβ : β ≠ .T) : SimP β (prj b) (prj b) := by
  cases b
  exacts [.F hβ, .S hβ]

lemma fv_prj (b : Bool) : LTerm.fv (prj b) = ∅ := by cases b <;> rfl

/-- The `fsplit`/`ssplit` case of `simP_parSplit`, over the side `b`. -/
theorem simP_prjSplit (b : Bool) {β : Lab} {γ : List Bool} {P₀ P₁ R₀ R₁ : LTerm}
    (sq : sp = true) (hβ : β ≠ .T) (c : Conv (erase P₀) (erase P₁))
    (h0 : SplitDev sp (prjTag b) (.fin (γ ++ [false])) (.app (prj b) P₀) R₀)
    (h1 : SplitDev sp (prjTag b) (.fin (γ ++ [true])) (.app (prj b) P₁) R₁)
    (ih0 : ∀ {a'}, SimP (.fin (γ ++ [false])) (.app (prj b) P₀) a' →
      SimSplitResult sp (prjTag b) (.fin (γ ++ [false])) a' R₀)
    (ih1 : ∀ {a'}, SimP (.fin (γ ++ [true])) (.app (prj b) P₁) a' →
      SimSplitResult sp (prjTag b) (.fin (γ ++ [true])) a' R₁)
    {a' : LTerm} (hs : SimP β (.app (prj b) (.pair (b :: γ) P₀ P₁)) a') :
    SimSplitResult sp (prjTag b) β a' (.pair γ R₀ R₁) := by
  have hc : β.cons b ≠ .T := Lab.cons_ne_T b hβ
  obtain ⟨f, X, rfl, kf, kX⟩ := hs.app_left hβ
  obtain rfl := kf.prj_left b hβ
  rw [argLab_prj] at kX
  obtain ⟨Q₀, Q₁, rfl, -, cq, k0, k1⟩ := kX.pair_left hc
  rw [compLab_split hβ] at k0 k1
  have s0 : SimP (.fin (γ ++ [false])) (.app (prj b) P₀) (.app (prj b) Q₀) :=
    .app (by simp) (.prj b (by simp)) (by rw [argLab_prj]; exact k0)
  have s1 : SimP (.fin (γ ++ [true])) (.app (prj b) P₁) (.app (prj b) Q₁) :=
    .app (by simp) (.prj b (by simp)) (by rw [argLab_prj]; exact k1)
  obtain ⟨c0, p0, sc0, f0⟩ := ih0 s0
  obtain ⟨c1, p1, sc1, f1⟩ := ih1 s1
  have hR := (splitDev_split b sq hβ c h0 h1).coherent.2
  have hC := (splitDev_split b sq hβ cq p0 p1).coherent.2
  refine ⟨.pair γ c0 c1, splitDev_split b sq hβ cq p0 p1, pair_sim hβ hR hC sc0 sc1, fun x hx => ?_⟩
  simp only [LTerm.fv, Finset.mem_union, not_or] at hx ⊢
  exact ⟨f0 x (by simp [LTerm.fv, fv_prj, hx.2.1]), f1 x (by simp [LTerm.fv, fv_prj, hx.2.2])⟩

/-- The `fbase`/`sbase` case of `simP_parSplit`, over the side `b`. -/
theorem simP_prjBase (b : Bool) {β : Lab} {x x' y : LTerm} (hβ : β ≠ .T)
    (ih : ∀ {a'}, SimP β x a' → SimSplitResult sp .tm β a' x')
    {a' : LTerm} (hs : SimP β (.app (prj b) (dApp b x y)) a') :
    SimSplitResult sp (prjTag b) β a' x' := by
  obtain ⟨f, X, rfl, kf, kX⟩ := hs.app_left hβ
  obtain rfl := kf.prj_left b hβ
  rw [argLab_prj] at kX
  obtain ⟨K, y₂, rfl, kK, ky⟩ := kX.dApp_left b (Lab.cons_ne_T b hβ)
  rw [sideLab_cons b hβ] at kK
  obtain ⟨c, pc, sc, fc⟩ := ih kK
  exact ⟨c, splitDev_prjBase b hβ pc ky.coherent.2, sc,
    fun z hz => fc z (fun hm => hz (by simp [LTerm.fv, fv_prj, fv_dApp, hm]))⟩

/-- The `lbase`/`rbase` case of `simP_parSplit`, over the side `b`. -/
theorem simP_dbase (b : Bool) {β : Lab} {x x' y : LTerm} (hβ : β ≠ .T) (hh : β.head = some b)
    (hc : Conv (erase (.app (prj (!b)) x)) (erase y))
    (ih : ∀ {a'}, SimP β x a' → SimSplitResult sp .tm β a' x')
    {a' : LTerm} (hs : SimP β (dApp b (.app (prj b) x) y) a') :
    SimSplitResult sp (sideTag b) β a' x' := by
  have hD : sideLab b β ≠ .T := sideLab_head b hβ hh ▸ Lab.tail_ne_T hβ
  obtain ⟨K, y₂, rfl, kK, ky⟩ := hs.dApp_left b hβ
  obtain ⟨h', x₂, rfl, kh, kx⟩ := kK.app_left hD
  obtain rfl := kh.prj_left b hD
  rw [argLab_prj, side_cons b hβ hh] at kx
  obtain ⟨c, pc, sc, fc⟩ := ih kx
  have cv : Conv (erase (.app (prj (!b)) x₂)) (erase y₂) :=
    Conv.lr_cond (erase_lc (coherent_prj _).lc) kx.conv hc ky.conv
  exact ⟨c, splitDev_dbase b hβ hh ky.coherent.2 cv pc, sc,
    fun z hz => fc z (fun hm => hz (by simp [LTerm.fv, fv_prj, fv_dApp, hm]))⟩

/-- The `lsplit`/`rsplit` case of `simP_parSplit`, over the side `b`. -/
theorem simP_dsplit (b : Bool) {β : Lab} {γ : List Bool} {y P₀ P₁ R₀ R₁ : LTerm}
    (sq : sp = true) (hβ : β ≠ .T) (hh : β.head = some b) (c : Conv (erase P₀) (erase P₁))
    (h0 : SplitDev sp (sideTag b) (.fin (b :: γ ++ [false])) (dApp b P₀ y) R₀)
    (h1 : SplitDev sp (sideTag b) (.fin (b :: γ ++ [true])) (dApp b P₁ y) R₁)
    (ih0 : ∀ {a'}, SimP (.fin (b :: γ ++ [false])) (dApp b P₀ y) a' →
      SimSplitResult sp (sideTag b) (.fin (b :: γ ++ [false])) a' R₀)
    (ih1 : ∀ {a'}, SimP (.fin (b :: γ ++ [true])) (dApp b P₁ y) a' →
      SimSplitResult sp (sideTag b) (.fin (b :: γ ++ [true])) a' R₁)
    {a' : LTerm} (hs : SimP β (dApp b (.pair γ P₀ P₁) y) a') :
    SimSplitResult sp (sideTag b) β a' (.pair (b :: γ) R₀ R₁) := by
  obtain ⟨hP, e, -⟩ := dsplit_pre b hβ hh γ y
  obtain ⟨K, y₂, rfl, kK, ky⟩ := hs.dApp_left b hβ
  obtain ⟨Q₀, Q₁, rfl, -, cq, k0, k1⟩ := kK.pair_left (hP ▸ Lab.tail_ne_T hβ)
  rw [sideLab_not b hβ hh] at ky
  have kT : ∀ j, SimP (sideLab (!b) (.fin (b :: γ ++ [j]))) y y₂ := fun j => by
    rw [sideLab_not b (by simp) rfl]; exact ky
  obtain ⟨c0, p0, sc0, f0⟩ := ih0 (.dApp b (by simp) (e false ▸ k0) (kT false))
  obtain ⟨c1, p1, sc1, f1⟩ := ih1 (.dApp b (by simp) (e true ▸ k1) (kT true))
  have hR := (splitDev_dsplit b sq hβ hh c h0 h1).coherent.2
  have hC := (splitDev_dsplit b sq hβ hh cq p0 p1).coherent.2
  refine ⟨.pair (b :: γ) c0 c1, splitDev_dsplit b sq hβ hh cq p0 p1,
    pair_sim hβ hR hC sc0 sc1, fun x hx => ?_⟩
  simp only [LTerm.fv, fv_dApp, Finset.mem_union, not_or] at hx ⊢
  exact ⟨f0 x (by simp [fv_dApp, hx.1.1, hx.2]), f1 x (by simp [fv_dApp, hx.1.2, hx.2])⟩

/-- **`SimP` commutes with `SplitDev`**: a `SimP` step from the source of a `SplitDev` derivation
gives a `SimSplitResult`. -/
theorem simP_parSplit : ∀ {m : Tag} {β : Lab} {a c : LTerm}, SplitDev sp m β a c → ∀ {a' : LTerm},
    SimP β a a' → SimSplitResult sp m β a' c := by
  intro m β a c h
  induction h with
  | tpos h1 h2 h3 =>
    intro a' hs
    have hA := hs.coherent.2
    exact ⟨a', .tpos hA hA (.refl _), .inr (.tpos h2 hA (h3.symm.trans hs.conv)), fun _ h => h⟩
  | fvar x hβ =>
    intro a' hs
    cases hs with
    | tpos => exact absurd rfl hβ
    | fvar => exact ⟨_, .fvar x hβ, .inl rfl, fun _ h => h⟩
  | D hβ =>
    intro a' hs
    rw [hs.D_left hβ]; exact ⟨_, .D hβ, .inl rfl, fun _ h => h⟩
  | F hβ =>
    intro a' hs
    rw [hs.F_left hβ]; exact ⟨_, .F hβ, .inl rfl, fun _ h => h⟩
  | S hβ =>
    intro a' hs
    rw [hs.S_left hβ]; exact ⟨_, .S hβ, .inl rfl, fun _ h => h⟩
  | abs L t t' hβ hb ih =>
    intro a' hs
    obtain ⟨t₂, rfl, L₂, hL₂⟩ := hs.abs_left hβ
    fresh z ∉ L ∪ L₂ ∪ LTerm.fv t ∪ LTerm.fv t₂ ∪ LTerm.fv t' with ⟨zL, zL₂, zt, zt₂, zt'⟩
    obtain ⟨c, hc, hsc, hfv⟩ := ih z zL (hL₂ z zL₂)
    refine ⟨.abs (LabRename.closeRec 0 z c), parSplit_abs_close hβ zt₂ hc, .inr ?_, fun x hx => ?_⟩
    · have := simP_abs_close hβ (z := z) (hb z zL).coherent.2 hc.coherent.2.lc hsc
      rwa [closeRec_openTerm_fvar zt'] at this
    · exact fv_close_of_openTerm (t := t₂) hx (fun _ h => hfv x h)
  | @app β t t' u u' hβ h1 h2 ih1 ih2 =>
    intro a' hs
    obtain ⟨t₂, u₂, rfl, k1, k2⟩ := hs.app_left hβ
    obtain ⟨c1, p1, s1, f1⟩ := ih1 k1
    obtain ⟨c2, p2, s2, f2⟩ := ih2 k2
    refine ⟨.app c1 c2, .app hβ p1 (by rw [← k1.argLab_eq hβ]; exact p2), .inr ?_,
      fun x hx => ?_⟩
    · exact .app hβ (Sim.toSimP s1 h1.coherent.2)
        (Sim.toSimP (Sim.mono s2 (h1.argLab_le hβ)) h2.coherent.2)
    · simp only [LTerm.fv, Finset.mem_union, not_or] at hx ⊢
      exact ⟨f1 x hx.1, f2 x hx.2⟩
  | @pair β α a a' b b' hβ c1 c2 h1 h2 ih1 ih2 =>
    intro w hs
    obtain ⟨a₂, b₂, rfl, -, cv2, k1, k2⟩ := hs.pair_left hβ
    obtain ⟨ca, pa, sa, fa⟩ := ih1 k1
    obtain ⟨cb, pb, sb, fb⟩ := ih2 k2
    have cv : Conv (erase ca) (erase cb) := (Sim.conv_erase sa).symm.trans
        (c2.trans (Sim.conv_erase sb))
    refine ⟨.pair α ca cb, .pair hβ cv2 cv pa pb, .inr ?_, fun x hx => ?_⟩
    · exact simP_pair hβ (.pair c2 h1.coherent.2 h2.coherent.2)
        (.pair cv pa.coherent.2 pb.coherent.2)
        (Sim.toSimP sa h1.coherent.2) (Sim.toSimP sb h2.coherent.2)
    · simp only [LTerm.fv, Finset.mem_union, not_or] at hx ⊢
      exact ⟨fa x hx.1, fb x hx.2⟩
  | @beta L β t t' u u' hβ hb hu ihb ihu =>
    intro a' hs
    obtain ⟨f₂, u₂, rfl, kf, ku⟩ := hs.app_left hβ
    obtain ⟨t₂, rfl, L₂, hL₂⟩ := kf.abs_left hβ
    have e : argLab (.abs t) β = .nil := by simp [argLab, hβ]
    rw [e] at ku
    fresh z ∉ L ∪ L₂ ∪ LTerm.fv t ∪ LTerm.fv t₂ ∪ LTerm.fv t' with ⟨zL, zL₂, zt, zt₂, zt'⟩
    obtain ⟨c, hc, hsc, hfv⟩ := ihb z zL (hL₂ z zL₂)
    obtain ⟨cu, pu, su, fu⟩ := ihu ku
    obtain ⟨w, ew, L₄, hL₄⟩ := (parSplit_abs_close hβ zt₂ hc).abs_inv hβ
    simp only [LTerm.abs.injEq] at ew
    subst ew
    have habs : SimP β (.abs t') (.abs (LabRename.closeRec 0 z c)) := by
      have := simP_abs_close hβ (z := z) (hb z zL).coherent.2 hc.coherent.2.lc hsc
      rwa [closeRec_openTerm_fvar zt'] at this
    refine ⟨openTerm (LabRename.closeRec 0 z c) cu, .beta L₄ hβ hL₄ pu,
      .inr (simP_openTerm habs hβ (Sim.toSimP su hu.coherent.2)), fun x hx => ?_⟩
    simp only [LTerm.fv, Finset.mem_union, not_or] at hx
    exact fv_openRec_term (fu x hx.2) _ 0 (fv_close_of_openTerm (t := t₂) hx.1 (fun _ h => hfv x h))
  | dev hm _ ih =>
    intro a' hs
    obtain ⟨c, p, s, f⟩ := ih hs
    exact ⟨c, .dev hm p, s, f⟩
  | fbase hβ _ _ ih => exact fun hs => simP_prjBase false hβ ih hs
  | @fsplit β γ P₀ P₁ R₀ R₁ sq hβ c h0 h1 ih0 ih1 =>
    exact fun hs => simP_prjSplit false sq hβ c h0 h1 ih0 ih1 hs
  | sbase hβ _ _ ih => exact fun hs => simP_prjBase true hβ ih hs
  | @ssplit β γ P₀ P₁ R₀ R₁ sq hβ c h0 h1 ih0 ih1 =>
    exact fun hs => simP_prjSplit true sq hβ c h0 h1 ih0 ih1 hs
  | lbase hβ hh _ hc _ ih => exact fun hs => simP_dbase false hβ hh hc ih hs
  | lsplit sq hβ hh c h0 h1 ih0 ih1 =>
    exact fun hs => simP_dsplit false sq hβ hh c h0 h1 ih0 ih1 hs
  | rbase hβ hh _ hc _ ih => exact fun hs => simP_dbase true hβ hh hc ih hs
  | rsplit sq hβ hh c h0 h1 ih0 ih1 =>
    exact fun hs => simP_dsplit true sq hβ hh c h0 h1 ih0 ih1 hs

/-- A `SimP` step lifts along `ParSplit` at `.nil`: `ParSplit sp .nil a c` and `a ~ a'` give
`ParSplit sp .nil a' c'` with `c ~ c'`. -/
theorem parSplit_sim_of_simP {a c a' : LTerm} (h : ParSplit sp .nil a c) (hs : SimP .nil a a') :
    ∃ c', ParSplit sp .nil a' c' ∧ Sim .nil c c' := by
  obtain ⟨c', p, s, -⟩ := simP_parSplit h hs
  exact ⟨c', p, s⟩

end RProjectionPlus

end SPEta
