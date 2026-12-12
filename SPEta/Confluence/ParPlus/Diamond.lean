import SPEta.Confluence.ParPlus.Join
import SPEta.RProjectionPlus.RawPHelpers
import SPEta.RProjectionPlus.SimAndXTrees

/-!
# The diamond of `ParSplit true` up to `ChainParSplitJoin` (`parSplit_diamond`)

If `a` is coherent and `Wf β`, `ParSplit true β a d₁` and `ParSplit true β a d₂`, then `d₁` and
`d₂` reach terms related by `Sim β` by `ChainParSplit` (`ChainParSplitJoin`). The proof is by
induction on the size `ParPlus.sz a` (`parSplitDiamondAt_all`).
-/

namespace SPEta

open PreTerm (openTerm closeRec sz)

set_option autoImplicit false

namespace ParPlus

open LabTerm LTerm LabSys RProjection RProjectionPlus Relation LabRename
open RProjectionPlus (prj prjTag wf_prj coherent_prj)

/-! ## Size -/

def sz : LTerm → ℕ
  | .bvar _ | .fvar _ | .D | .F | .S => 1
  | .abs t => sz t + 1
  | .app t u => sz t + sz u + 1
  | .pair _ a b => sz a + sz b + 1

lemma sz_openRec (x : ℕ) : ∀ (t : LTerm) (k : ℕ), sz (LTerm.openRec k (.fvar x) t) = sz t
  | .bvar i, k => by by_cases h : i = k <;> simp [LTerm.openRec, sz, h]
  | .fvar _, _ | .D, _ | .F, _ | .S, _ => rfl
  | .abs t, k => by simp [LTerm.openRec, sz, sz_openRec x t (k + 1)]
  | .app t u, k => by simp [LTerm.openRec, sz, sz_openRec x t k, sz_openRec x u k]
  | .pair α a b, k => by simp [LTerm.openRec, sz, sz_openRec x a k, sz_openRec x b k]

lemma sz_openTerm (t : LTerm) (x : ℕ) : sz (openTerm t (.fvar x)) = sz t := sz_openRec x t 0

/-! ## Joins up to `Sim` -/

def ChainParSplitJoin (β ℓh : Lab) (d₁ d₂ : LTerm) : Prop :=
  ∃ y₁ y₂, ChainParSplit β ℓh d₁ y₁ ∧ ChainParSplit β ℓh d₂ y₂ ∧ Sim β y₁ y₂

lemma ChainParSplitJoin.symm {β ℓh : Lab} {d₁ d₂ : LTerm} (h : ChainParSplitJoin β ℓh d₁ d₂) :
    ChainParSplitJoin β ℓh d₂ d₁ := by
  obtain ⟨y₁, y₂, j1, j2, s⟩ := h
  exact ⟨y₂, y₁, j2, j1, (Sim.equivalence β).symm s⟩

lemma ChainParSplitJoin.weaken {β ℓ₀ ℓh : Lab} {d₁ d₂ : LTerm} (h : ChainParSplitJoin β ℓh d₁ d₂)
    (hle : LabLe ℓ₀ ℓh) :
    ChainParSplitJoin β ℓ₀ d₁ d₂ := by
  obtain ⟨y₁, y₂, ⟨g₁, w₁, p₁⟩, ⟨g₂, w₂, p₂⟩, s⟩ := h
  exact ⟨y₁, y₂, ⟨g₁, w₁.weaken hle, p₁⟩, ⟨g₂, w₂.weaken hle, p₂⟩, s⟩

lemma ChainParSplit.refl {sp : Bool} {β ℓh : Lab} {d : LTerm} (h : ChainTerm β ℓh d)
    (c : Coherent d) :
    ChainParSplit β ℓh d d sp :=
  ⟨d, .refl h, of_par (LabSys.Par.refl c β)⟩

lemma chainParSplitJoin_refl {β ℓh : Lab} {d : LTerm} (h : ChainTerm β ℓh d) (c : Coherent d) :
    ChainParSplitJoin β ℓh d d :=
  ⟨d, d, .refl h c, .refl h c, .inl rfl⟩

lemma chainParSplitJoin_T {ℓh : Lab} {d₁ d₂ : LTerm} (c1 : Coherent d₁) (c2 : Coherent d₂)
    (cv : Conv (erase d₁) (erase d₂)) : ChainParSplitJoin .T ℓh d₁ d₂ :=
  ⟨d₁, d₂, .refl (chainTerm_T _ _) c1, .refl (chainTerm_T _ _) c2, .inr (.tpos c1 c2 cv)⟩

lemma ChainParSplit.coherent {sp : Bool} {β ℓh : Lab} {x y : LTerm}
    (h : ChainParSplit β ℓh x y sp) :
    Coherent y := by
  obtain ⟨_, _, p⟩ := h
  exact p.cc.2.1

lemma ChainParSplit.bound {sp : Bool} {β ℓh : Lab} (hβ : β ≠ .T) {x y : LTerm}
    (h : ChainParSplit β ℓh x y sp) :
    LabLe ℓh (argLab y β) := by
  obtain ⟨_, w, p⟩ := h
  exact LabLe.trans w.last.2 (p.argLab_le hβ)

/-! ## Congruences -/

lemma sim_appR {β : Lab} (hβ : β ≠ .T) {t v w : LTerm} (ct : Coherent t)
    (h : Sim (argLab t β) v w) : Sim β (.app t v) (.app t w) := by
  rcases h with rfl | h
  · exact .inl rfl
  · exact .inr (.app hβ (SimP.refl ct _) h)

lemma sim_app {β : Lab} (hβ : β ≠ .T) {t t' u u' : LTerm} (ct : Coherent t) (cu : Coherent u)
    (h1 : Sim β t t') (h2 : Sim (argLab t β) u u') : Sim β (.app t u) (.app t' u') := by
  rcases h1 with rfl | h1
  · exact sim_appR hβ ct h2
  · rcases h2 with rfl | h2
    · exact .inr (.app hβ h1 (SimP.refl cu _))
    · exact .inr (.app hβ h1 h2)

lemma sim_pair {β : Lab} (hβ : β ≠ .T) {α : List Bool} {a a' b b' : LTerm}
    (c : Coherent (.pair α a b)) (c' : Coherent (.pair α a' b')) (h1 : Sim (compLab α false β) a a')
    (h2 : Sim (compLab α true β) b b') : Sim β (.pair α a b) (.pair α a' b') := by
  have k := c.pair_inv
  have k' := c'.pair_inv
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact .inl rfl
  · exact .inr (.pair hβ k.1 k'.1 (SimP.refl k.2.1 _) h2)
  · exact .inr (.pair hβ k.1 k'.1 h1 (SimP.refl k.2.2 _))
  · exact .inr (.pair hβ k.1 k'.1 h1 h2)

theorem chainParSplitJoin_app {β ℓA ℓB : Lab} (hβ : β ≠ .T) {a₁ a₂ b₁ b₂ : LTerm}
    (hA : ChainParSplitJoin β ℓA a₁ a₂)
    (hB : ChainParSplitJoin ℓA ℓB b₁ b₂) (ca₁ : Coherent a₁) (ca₂ : Coherent a₂) (cb₁ : Coherent b₁)
    (cb₂ : Coherent b₂) :
    ChainParSplitJoin β .nil (.app a₁ b₁) (.app a₂ b₂) := by
  obtain ⟨y₁, y₂, ja₁, ja₂, sa⟩ := hA
  obtain ⟨z₁, z₂, jb₁, jb₂, sb⟩ := hB
  exact ⟨.app y₁ z₁, .app y₂ z₂, chainParSplit_app hβ ja₁ jb₁ ca₁ cb₁,
      chainParSplit_app hβ ja₂ jb₂ ca₂ cb₂,
    sim_app hβ ja₁.coherent jb₁.coherent sa (Sim.mono sb (ja₁.bound hβ))⟩

theorem chainParSplit_appD {sp : Bool} {β ℓ : Lab} (hβ : β ≠ .T) {u y : LTerm}
    (h : ChainParSplit β.piFst ℓ u y sp)
    (cu : Coherent u) :
    ChainParSplit β β.piSnd (.app .D u) (.app .D y) sp := by
  obtain ⟨g, w, p⟩ := h
  exact ⟨.app .D g, Chain.appR hβ .D (by exact trivial) w cu, .app hβ (.D hβ) p⟩

theorem chainParSplitJoin_appD {β ℓ : Lab} (hβ : β ≠ .T) {u₁ u₂ : LTerm}
    (h : ChainParSplitJoin β.piFst ℓ u₁ u₂) (c1 : Coherent u₁) (c2 : Coherent u₂) :
    ChainParSplitJoin β β.piSnd (.app .D u₁) (.app .D u₂) := by
  obtain ⟨y₁, y₂, j1, j2, s⟩ := h
  exact ⟨_, _, chainParSplit_appD hβ j1 c1, chainParSplit_appD hβ j2 c2, sim_appR hβ .D s⟩

theorem chainParSplit_abs {sp : Bool} {β ℓ : Lab} (hβ : β ≠ .T) {t w : LTerm} {z : ℕ}
    (hz : z ∉ LTerm.fv t)
    (h : ChainParSplit β ℓ (openTerm t (.fvar z)) w sp) (ct : Coherent (openTerm t (.fvar z))) :
    ChainParSplit β .nil (.abs t) (.abs (closeRec 0 z w)) sp := by
  obtain ⟨g, wc, p⟩ := h
  refine ⟨.abs (closeRec 0 z g), wabs_close hβ hz wc ct, ?_⟩
  have e : openTerm (closeRec 0 z g) (.fvar z) = g := openTerm_close p.cc.1.lc
  exact parSplit_abs_close hβ (fv_closeRec z g 0) (by rw [e]; exact p)

/-! ## Labels -/

lemma pre_of_pre_cons {β : Lab} (hβ : β ≠ .T) {b : Bool} {γ : List Bool}
    (h : Pre (b :: γ) (β.cons b)) :
    Pre γ β := by
  cases β with
  | T => exact absurd rfl hβ
  | fin w => simpa [Lab.cons, Pre] using h

/-! ## Inversions of `ParSplit` -/

lemma parSplit_atom_inv {β : Lab} (hβ : β ≠ .T) {h w : LTerm} (hh : h = .D ∨ h = .F ∨ h = .S)
    (k : ParSplit true β h w) : w = h := by
  rcases hh with rfl | rfl | rfl <;> cases k <;> first | rfl | exact absurd rfl hβ |
    (rename_i hm h'; cases h' <;> exact absurd rfl hm)

lemma tag_prj (b : Bool) {m : Tag} (hm : m ≠ .tm) {β : Lab} {x w : LTerm}
    (h : SplitDev true m β (.app (prj b) x) w) : m = prjTag b := by
  cases b <;> cases h <;> first | rfl | exact absurd rfl hm

lemma tag_D {m : Tag} (hm : m ≠ .tm) {β : Lab} {P y w : LTerm}
    (h : SplitDev true m β (.app (.app .D P) y) w) : m = .l ∨ m = .r := by
  cases h <;> first | exact .inl rfl | exact .inr rfl | exact absurd rfl hm

lemma parSplit_prj_inv (b : Bool) {β : Lab} (hβ : β ≠ .T) {x w : LTerm}
    (h : ParSplit true β (.app (prj b) x) w) :
    (∃ x', w = .app (prj b) x' ∧ ParSplit true (β.cons b) x x') ∨
      SplitDev true (prjTag b) β (.app (prj b) x) w := by
  cases b <;> cases h with
  | tpos => exact absurd rfl hβ
  | app _ hF hx =>
    obtain rfl := parSplit_atom_inv hβ (by simp [prj]) hF
    exact .inl ⟨_, rfl, hx⟩
  | dev hm h' =>
    obtain rfl := tag_prj _ hm h'
    exact .inr h'

lemma parSplit_DD_inv {β : Lab} (hβ : β ≠ .T) {P y w : LTerm}
    (h : ParSplit true β (.app (.app .D P) y) w) :
    (∃ P' y', w = .app (.app .D P') y' ∧ ParSplit true β.piFst P P' ∧ ParSplit true β.piSnd y y') ∨
      SplitDev true .l β (.app (.app .D P) y) w ∨ SplitDev true .r β (.app (.app .D P) y) w := by
  cases h with
  | tpos => exact absurd rfl hβ
  | app _ hD hy =>
    cases hD with
    | tpos => exact absurd rfl hβ
    | app _ hD' hP =>
      obtain rfl := parSplit_atom_inv hβ (.inl rfl) hD'
      exact .inl ⟨_, _, rfl, hP, hy⟩
    | dev hm h' => cases h' <;> exact absurd rfl hm
  | dev hm h' =>
    rcases tag_D hm h' with rfl | rfl
    · exact .inr (.inl h')
    · exact .inr (.inr h')

/-! ## Chains of `DupStep` and `Cancel` steps -/

lemma fin_ne (w : List Bool) : Lab.fin w ≠ .T := by simp

lemma cast_wf {ℓ ℓ' : Lab} (e : ℓ = ℓ') {t : LTerm} (h : Wf ℓ t) : Wf ℓ' t := e ▸ h

lemma cast_parSplit {ℓ ℓ' : Lab} (e : ℓ = ℓ') {t t' : LTerm} (h : ParSplit true ℓ t t') :
    ParSplit true ℓ' t t' := e ▸ h

lemma wf_split {β : Lab} (hβ : β ≠ .T) {γ : List Bool} {a b : LTerm} (w : Wf β (.pair γ a b)) :
    Pre γ β ∧ Wf (.fin (γ ++ [false])) a ∧ Wf (.fin (γ ++ [true])) b :=
  ⟨w.1.resolve_left hβ, cast_wf (compLab_of hβ _ _) w.2.1, cast_wf (compLab_of hβ _ _) w.2.2⟩

lemma parSplit_split {β : Lab} (hβ : β ≠ .T) {γ : List Bool} {a b w : LTerm}
    (h : ParSplit true β (.pair γ a b) w) : ∃ a' b', w = .pair γ a' b' ∧
      ParSplit true (.fin (γ ++ [false])) a a' ∧ ParSplit true (.fin (γ ++ [true])) b b' := by
  obtain ⟨-, a', b', rfl, -, -, k0, k1⟩ := h.pair_left hβ
  exact ⟨a', b', rfl, cast_parSplit (compLab_of hβ _ _) k0, cast_parSplit (compLab_of hβ _ _) k1⟩

lemma cast_ns {ℓ ℓ' : Lab} (e : ℓ = ℓ') {t t' : LTerm} (h : NormStepAt ℓ t t') :
    NormStepAt ℓ' t t' := e ▸ h

lemma cast_wc {ℓ ℓ' ℓh : Lab} (e : ℓ = ℓ') {a b : LTerm} (h : Chain ℓ ℓh a b) :
    Chain ℓ' ℓh a b := e ▸ h

lemma wf_pair {ℓ : Lab} (hℓ : ℓ ≠ .T) {γ : List Bool} {a b : LTerm} (hp : Pre γ ℓ)
    (w0 : Wf (.fin (γ ++ [false])) a) (w1 : Wf (.fin (γ ++ [true])) b) : Wf ℓ (.pair γ a b) :=
  ⟨.inr hp, cast_wf (compLab_of hℓ _ _).symm w0, cast_wf (compLab_of hℓ _ _).symm w1⟩

lemma pre_cons_of_pre {β : Lab} (hβ : β ≠ .T) {b : Bool} {γ : List Bool} (h : Pre γ β) :
    Pre (b :: γ) (β.cons b) := by
  cases β with
  | T => exact absurd rfl hβ
  | fin w => simpa [Lab.cons, Pre] using h

lemma wf_FD {w : List Bool} {P u : LTerm} (hP : Wf (.fin w) P) :
    Wf (.fin w) (.app .F (.app (.app .D P) u)) :=
  ⟨trivial, trivial, trivial, ⟨trivial, trivial, cast_wf (piFst_cons_false (fin_ne w)).symm hP⟩,
    cast_wf (piSnd_cons_false (fin_ne w)).symm (wf_T u)⟩

lemma wf_SD {w : List Bool} {t P : LTerm} (hP : Wf (.fin w) P) :
    Wf (.fin w) (.app .S (.app (.app .D t) P)) :=
  ⟨trivial, trivial, trivial,
    ⟨trivial, trivial, cast_wf (piFst_cons_true (fin_ne w)).symm (wf_T t)⟩,
    cast_wf (piSnd_cons_true (fin_ne w)).symm hP⟩

lemma wf_DF {w : List Bool} {X y : LTerm} (hX : Wf (.fin (false :: w)) X) :
    Wf (.fin (false :: w)) (.app (.app .D (.app .F X)) y) :=
  ⟨trivial, ⟨trivial, trivial, cast_wf (piFst_cons_false (fin_ne w)).symm ⟨trivial, trivial, hX⟩⟩,
    cast_wf (piSnd_cons_false (fin_ne w)).symm (wf_T y)⟩

lemma wf_DP {w : List Bool} {P y : LTerm} (hP : Wf (.fin w) P) :
    Wf (.fin (false :: w)) (.app (.app .D P) y) :=
  ⟨trivial, ⟨trivial, trivial, cast_wf (piFst_cons_false (fin_ne w)).symm hP⟩,
    cast_wf (piSnd_cons_false (fin_ne w)).symm (wf_T y)⟩

lemma wf_DS {w : List Bool} {X y : LTerm} (hX : Wf (.fin (true :: w)) X) :
    Wf (.fin (true :: w)) (.app (.app .D y) (.app .S X)) :=
  ⟨trivial, ⟨trivial, trivial, cast_wf (piFst_cons_true (fin_ne w)).symm (wf_T y)⟩,
    cast_wf (piSnd_cons_true (fin_ne w)).symm ⟨trivial, trivial, hX⟩⟩

lemma wf_DQ {w : List Bool} {y P : LTerm} (hP : Wf (.fin w) P) :
    Wf (.fin (true :: w)) (.app (.app .D y) P) :=
  ⟨trivial, ⟨trivial, trivial, cast_wf (piFst_cons_true (fin_ne w)).symm (wf_T y)⟩,
    cast_wf (piSnd_cons_true (fin_ne w)).symm hP⟩


theorem dupCancel_chain {β : Lab} (hβ : β ≠ .T) {δ : List Bool} {M M₀ M₁ : LTerm} (hpre : Pre δ β)
    (hM : ∀ γ a b, M ≠ .pair γ a b) (wM : Wf β M) (wMj : ∀ j : Bool, Wf (.fin (δ ++ [j])) M)
    (s0 : NormStepAt (.fin (δ ++ [false])) M M₀) (s1 : NormStepAt (.fin (δ ++ [true])) M M₁)
    (w0 : Wf (.fin (δ ++ [false])) M₀) (w1 : Wf (.fin (δ ++ [true])) M₁) :
    Chain β .nil M (.pair δ M₀ M₁) := by
  have wpair : ∀ {a b : LTerm}, Wf (.fin (δ ++ [false])) a → Wf (.fin (δ ++ [true])) b →
      ChainTerm β .nil (.pair δ a b) := fun wa wb => ⟨wf_pair hβ hpre wa wb, LabLe.nil_le _⟩
  have p : CStep DupStep β M (.pair δ M M) := .root hβ (DupStep.mk hpre hM)
  refine ((Chain.single ⟨wM, LabLe.nil_le _⟩ (.inl (.inl (.inr p))) (wpair (wMj _) (wMj _))).tail
    (.inl (.inl (.inl (.pairL (cast_ns (compLab_of hβ _ _).symm s0))))) (wpair w0 (wMj _))).tail
    (.inl (.inl (.inl (.pairR (cast_ns (compLab_of hβ _ _).symm s1))))) (wpair w0 w1)

/-- `F [P₀,P₁]_{0γ} ↠ [F P₀, F P₁]_γ` and `S [P₀,P₁]_{1γ} ↠ [S P₀, S P₁]_γ`, where `↠` is
`Chain β .nil`. -/
theorem chain_prj_split (b : Bool) {β : Lab} (hβ : β ≠ .T) {γ : List Bool} {P₀ P₁ : LTerm}
    (w : Wf β (.app (prj b) (.pair (b :: γ) P₀ P₁))) :
    Chain β .nil (.app (prj b) (.pair (b :: γ) P₀ P₁))
      (.pair γ (.app (prj b) P₀) (.app (prj b) P₁)) := by
  have hb := Lab.cons_ne_T b hβ
  obtain ⟨hp0, w0, w1⟩ := wf_split hb
    (show Wf (β.cons b) (.pair (b :: γ) P₀ P₁) by cases b <;> exact w.2.2)
  have wP : ∀ j : Bool, Wf (.fin (b :: (γ ++ [j]))) (.pair (b :: γ) P₀ P₁) :=
    fun _ => wf_pair (fin_ne _) (by simp [Pre]) w0 w1
  refine dupCancel_chain hβ (pre_of_pre_cons hβ hp0)
      (fun _ _ _ h => by cases b <;> cases h) w ?_ ?_ ?_ ?_ ?_
    <;> cases b
  all_goals first
    | exact fun j => ⟨trivial, trivial, wP j⟩
    | exact .appR (RProjection.normStepAt_cancel (ℓ := .fin _) (i := false) (by simp [Pre]) _ _)
    | exact .appR (RProjection.normStepAt_cancel (ℓ := .fin _) (i := true) (by simp [Pre]) _ _)
    | exact ⟨trivial, trivial, w0⟩
    | exact ⟨trivial, trivial, w1⟩

/-- `D [R₀,R₁]_γ Y ↠ [D R₀ Y, D R₁ Y]_{0γ}`, where `↠` is `Chain (β'.cons false) .nil`. -/
theorem chain_D_split_left {β' : Lab} (hβ' : β' ≠ .T) {γ : List Bool} {Y R₀ R₁ : LTerm}
    (w : Wf (β'.cons false) (.app (.app .D (.pair γ R₀ R₁)) Y)) :
    Chain (β'.cons false) .nil (.app (.app .D (.pair γ R₀ R₁)) Y)
      (.pair (false :: γ) (.app (.app .D R₀) Y) (.app (.app .D R₁) Y)) := by
  obtain ⟨hp0, w0, w1⟩ := wf_split hβ' (cast_wf (piFst_cons_false hβ') w.2.1.2.2)
  exact dupCancel_chain (Lab.cons_ne_T false hβ') (pre_cons_of_pre hβ' hp0)
      (fun _ _ _ h => by cases h) w
    (fun _ => wf_DP (wf_pair (fin_ne _) (by simp [Pre]) w0 w1))
    (.appL (.appR (cast_ns (piFst_cons_false (fin_ne _)).symm
        (RProjection.normStepAt_cancel (i := false) (by simp [Pre]) _ _))))
    (.appL (.appR (cast_ns (piFst_cons_false (fin_ne _)).symm
        (RProjection.normStepAt_cancel (i := true) (by simp [Pre]) _ _))))
    (wf_DP w0) (wf_DP w1)

/-- `D Y [R₀,R₁]_γ ↠ [D Y R₀, D Y R₁]_{1γ}`, where `↠` is `Chain (β'.cons true) .nil`. -/
theorem chain_D_split_right {β' : Lab} (hβ' : β' ≠ .T) {γ : List Bool} {Y R₀ R₁ : LTerm}
    (w : Wf (β'.cons true) (.app (.app .D Y) (.pair γ R₀ R₁))) :
    Chain (β'.cons true) .nil (.app (.app .D Y) (.pair γ R₀ R₁))
      (.pair (true :: γ) (.app (.app .D Y) R₀) (.app (.app .D Y) R₁)) := by
  obtain ⟨hp0, w0, w1⟩ := wf_split hβ' (cast_wf (piSnd_cons_true hβ') w.2.2)
  exact dupCancel_chain (Lab.cons_ne_T true hβ') (pre_cons_of_pre hβ' hp0)
      (fun _ _ _ h => by cases h) w
    (fun _ => wf_DQ (wf_pair (fin_ne _) (by simp [Pre]) w0 w1))
    (.appR (cast_ns (piSnd_cons_true (fin_ne _)).symm
        (RProjection.normStepAt_cancel (i := false) (by simp [Pre]) _ _)))
    (.appR (cast_ns (piSnd_cons_true (fin_ne _)).symm
        (RProjection.normStepAt_cancel (i := true) (by simp [Pre]) _ _)))
    (wf_DQ w0) (wf_DQ w1)

/-! ## Pairs of joins -/

/-- Componentwise joins at `γj` give a join of `[a₀,a₁]_γ` with anything that reaches
`[b₀,b₁]_γ` by a chain. -/
theorem chainParSplitJoin_pair_split {β : Lab} (hβ : β ≠ .T) {γ : List Bool} (hp : Pre γ β)
    {ℓ₀ ℓ₁ : Lab} {a₀ a₁ b₀ b₁ X : LTerm} (j0 : ChainParSplitJoin (.fin (γ ++ [false])) ℓ₀ a₀ b₀)
    (j1 : ChainParSplitJoin (.fin (γ ++ [true])) ℓ₁ a₁ b₁) (ca : Coherent (.pair γ a₀ a₁))
    (c : Chain β .nil X (.pair γ b₀ b₁)) (cX : Coherent X) :
    ChainParSplitJoin β .nil (.pair γ a₀ a₁) X := by
  rw [← compLab_of hβ] at j0 j1
  obtain ⟨y₀, z₀, k0, l0, s0⟩ := j0
  obtain ⟨y₁, z₁, k1, l1, s1⟩ := j1
  have J1 := chainParSplit_pair hβ hp k0 k1 ca
  have J2 := ChainParSplit.of_chain c (chainParSplit_pair hβ hp l0 l1 (c.coherent cX))
  exact ⟨_, _, J1, J2, sim_pair hβ J1.coherent J2.coherent s0 s1⟩

/-- Lift a join under `F (D · u)` and contract the `fbase` redex. -/
theorem chainParSplit_fbase {sp : Bool} {β ℓ : Lab} (hβ : β ≠ .T) {t y u : LTerm}
    (h : ChainParSplit β ℓ t y sp)
    (ct : Coherent t)
    (cu : Coherent u) : ChainParSplit β .nil (.app .F (.app (.app .D t) u)) y sp := by
  obtain ⟨g, w, p⟩ := h
  have hb := Lab.cons_ne_T false hβ
  have w2 := Chain.appR hb .D (by exact trivial) (cast_wc (piFst_cons_false hβ).symm w) ct
  have w3 := Chain.appL hb w2 (.app .D ct) cu (cast_wf (piSnd_cons_false hβ).symm (wf_T u))
  have w4 := Chain.appR hβ .F (by exact trivial) w3 (.app (.app .D ct) cu)
  exact ⟨_, w4.weaken (LabLe.nil_le _), .dev (by decide) (.fbase hβ p cu)⟩

/-- Lift a join under `S (D t ·)` and contract the `sbase` redex. -/
theorem chainParSplit_sbase {sp : Bool} {β ℓ : Lab} (hβ : β ≠ .T) {t y u : LTerm}
    (h : ChainParSplit β ℓ u y sp)
    (ct : Coherent t)
    (cu : Coherent u) : ChainParSplit β .nil (.app .S (.app (.app .D t) u)) y sp := by
  obtain ⟨g, w, p⟩ := h
  have hb := Lab.cons_ne_T true hβ
  have w2 := Chain.appR hb (.app .D ct)
      ⟨trivial, trivial, cast_wf (piFst_cons_true hβ).symm (wf_T t)⟩
    (cast_wc (piSnd_cons_true hβ).symm w) cu
  have w4 := Chain.appR hβ .S (by exact trivial) w2 (.app (.app .D ct) cu)
  exact ⟨_, w4.weaken (LabLe.nil_le _), .dev (by decide) (.sbase hβ ct p)⟩

/-! ## The statement -/

def ParSplitDiamondAt (a : LTerm) : Prop := ∀ (β : Lab) (d₁ d₂ : LTerm), Coherent a → Wf β a →
    ParSplit true β a d₁ → ParSplit true β a d₂ → ChainParSplitJoin β (argLab a β) d₁ d₂

/-! ## Substitution -/

/-- `SplitDev` is closed under substituting terms related by `ParSplit sp .nil`. -/
theorem splitDev_lsubst {sp : Bool} (x : ℕ) {u u' : LTerm} (hu : ParSplit sp .nil u u') :
    ∀ {m : Tag} {β : Lab} {t t' : LTerm}, SplitDev sp m β t t' →
      SplitDev sp m β (lsubst x u t) (lsubst x u' t') := by
  intro m β t t' h
  have hA := hu.cc
  have hl : u.lc ∧ u'.lc := ⟨hA.1.lc, hA.2.1.lc⟩
  have cs : ∀ {a b : LTerm} (v : LTerm), v.lc → Conv (erase a) (erase b) →
      Conv (erase (lsubst x v a)) (erase (lsubst x v b)) := by
    intro a b v hv c
    rw [erase_lsubst, erase_lsubst]; exact LRSystem.Conv.substVar_of_lc x (erase_lc hv) c
  have opn : ∀ {β : Lab} {t t' : LTerm} {L : Finset ℕ},
      (∀ y ∉ L, SplitDev sp .tm β (lsubst x u (openTerm t (.fvar y)))
        (lsubst x u' (openTerm t' (.fvar y)))) →
      ∀ y ∉ L ∪ {x}, SplitDev sp .tm β (openTerm (lsubst x u t) (.fvar y))
        (openTerm (lsubst x u' t') (.fvar y)) := by
    intro β t t' L k y hy
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    have := k y hy.1
    unfold LTerm.openTerm at this ⊢
    rwa [lsubst_openRec hy.2 hl.1, lsubst_openRec hy.2 hl.2] at this
  induction h with
  | tpos h1 h2 h3 =>
    refine .tpos (coherent_lsubst x hA.1 h1) (coherent_lsubst x hA.2.1 h2) ?_
    rw [erase_lsubst, erase_lsubst]
    exact (LRSystem.Conv.substVar_of_lc x (erase_lc hl.1) h3).trans
      (Conv.substVar x (erase_lc hl.1) (erase_lc hl.2) hu.conv (erase_lc h2.lc))
  | fvar y hβ =>
    by_cases h : y = x
    · simp only [lsubst, h, ite_true]; exact hu.mono (LabLe.nil_le _)
    · simp only [lsubst, h, ite_false]; exact .fvar y hβ
  | D hβ => exact .D hβ
  | F hβ => exact .F hβ
  | S hβ => exact .S hβ
  | abs L t t' hβ _ ih => exact .abs _ _ _ hβ (opn ih)
  | app hβ _ _ ih1 ih2 => exact .app hβ ih1 (ih2.mono (argLab_le_lsubst x u _ _))
  | pair hβ c1 c2 _ _ ih1 ih2 => exact .pair hβ (cs u hl.1 c1) (cs u' hl.2 c2) ih1 ih2
  | @beta L β t t' v v' hβ _ _ ih ihv =>
    have e : lsubst x u' (openTerm t' v') = openTerm (lsubst x u' t') (lsubst x u' v') :=
      LabSys.lsubst_openRec_gen x hl.2 v' t' 0
    rw [e]
    exact .beta _ hβ (opn ih) ihv
  | dev hm _ ih => exact .dev hm ih
  | fbase hβ _ hv ih => exact .fbase hβ ih (coherent_lsubst x hA.1 hv)
  | fsplit sq hβ c _ _ ih0 ih1 => exact .fsplit sq hβ (cs u hl.1 c) ih0 ih1
  | sbase hβ ht _ ih => exact .sbase hβ (coherent_lsubst x hA.1 ht) ih
  | ssplit sq hβ c _ _ ih0 ih1 => exact .ssplit sq hβ (cs u hl.1 c) ih0 ih1
  | lbase hβ hh hy hc _ ih => exact .lbase hβ hh (coherent_lsubst x hA.1 hy) (cs u hl.1 hc) ih
  | lsplit sq hβ hh c _ _ ih0 ih1 => exact .lsplit sq hβ hh (cs u hl.1 c) ih0 ih1
  | rbase hβ hh hy hc _ ih => exact .rbase hβ hh (coherent_lsubst x hA.1 hy) (cs u hl.1 hc) ih
  | rsplit sq hβ hh c _ _ ih0 ih1 => exact .rsplit sq hβ hh (cs u hl.1 c) ih0 ih1

lemma sim_lsubst {β : Lab} {z : ℕ} {t t' u u' : LTerm} (ct : Coherent t) (cu : Coherent u)
    (h1 : Sim β t t') (h2 : Sim .nil u u') : Sim β (lsubst z u t) (lsubst z u' t') := by
  have h1' : t = t' ∨ SimP β t t' := h1
  rcases h2 with rfl | h2
  · rcases h1' with rfl | h1'
    · exact .inl rfl
    · exact .inr (simP_lsubst z (SimP.refl cu _) h1')
  · rcases h1' with rfl | h1'
    · exact .inr (simP_lsubst z h2 (SimP.refl ct _))
    · exact .inr (simP_lsubst z h2 h1')

lemma openTerm_close_eq {z : ℕ} {s e : LTerm} (hs : s.lc) :
    openTerm (closeRec 0 z s) e = lsubst z e s := by
  have h1 := lsubst_openTerm_fresh (x := z) e (closeRec 0 z s) 0 (fv_closeRec z s 0)
  have h2 : openTerm (closeRec 0 z s) (.fvar z) = s := openTerm_close hs
  unfold LTerm.openTerm at h2 ⊢
  rw [h2] at h1
  exact h1.symm

/-- A β-reduct joins by substituting the joins of body and argument. -/
theorem chainParSplit_subst {sp : Bool} {β ℓ ℓu : Lab} {t u s e : LTerm} {z : ℕ}
    (hz : z ∉ LTerm.fv t)
    (hb : ChainParSplit β ℓ (openTerm t (.fvar z)) s sp) (hu : ChainParSplit .nil ℓu u e sp)
    (cb : Coherent (openTerm t (.fvar z))) (cu : Coherent u) : ChainParSplit β .nil (openTerm t u)
    (lsubst z e s) sp := by
  obtain ⟨g, w, p⟩ := hb
  obtain ⟨gu, wu, pu⟩ := hu
  have hwu : Wf .nil u := wu.1.1
  have c1 := w.subst (z := z) cu hwu cb
  have e1 : lsubst z u (openTerm t (.fvar z)) = openTerm t u := by
    unfold LTerm.openTerm; exact lsubst_openTerm_fresh u t 0 hz
  rw [e1] at c1
  have c2 := chain_lsubst (x := z) cu (wu.weaken (LabLe.nil_le _)) (w.coherent cb) w.last.1
  exact ⟨_, (c1.weaken (LabLe.nil_le _)).trans (c2.weaken (LabLe.nil_le _)), splitDev_lsubst z pu p⟩

/-- A β-redex joins by joining body and argument, then contracting. -/
theorem chainParSplit_beta {sp : Bool} {β ℓ ℓu : Lab} (hβ : β ≠ .T) {t u s e : LTerm} {z : ℕ}
    (hz : z ∉ LTerm.fv t)
    (hb : ChainParSplit β ℓ (openTerm t (.fvar z)) s sp) (hu : ChainParSplit .nil ℓu u e sp)
    (ca : Coherent (.abs t))
    (cb : Coherent (openTerm t (.fvar z))) (cu : Coherent u) :
    ChainParSplit β .nil (.app (.abs t) u) (lsubst z e s) sp := by
  obtain ⟨g, w, p⟩ := hb
  obtain ⟨gu, wu, pu⟩ := hu
  have wa := wabs_close hβ hz w cb
  have c1 := Chain.appL hβ wa ca cu wu.1.1
  have hA : argLab (.abs (closeRec 0 z g)) β = .nil := by simp [argLab, hβ]
  have c2 := Chain.appR hβ (wa.coherent ca) wa.last.1 (by rw [hA]; exact wu) cu
  have e1 : openTerm (closeRec 0 z g) (.fvar z) = g := openTerm_close p.cc.1.lc
  have pa := parSplit_abs_close hβ (fv_closeRec z g 0) (by rw [e1]; exact p)
  obtain ⟨s', he, L', hb'⟩ := pa.abs_inv hβ
  injection he with he
  subst he
  have pb : ParSplit sp β (.app (.abs (closeRec 0 z g)) gu) (openTerm (closeRec 0 z s) e) :=
    .beta L' hβ hb' pu
  rw [openTerm_close_eq p.cc.2.1.lc] at pb
  exact ⟨_, c1.trans (c2.weaken (LabLe.nil_le _)), pb⟩

/-! ## Root cases (one side contracts a root redex) -/

theorem root_beta {β : Lab} (hβ : β ≠ .T) {t u d₁ d₂ : LTerm}
    (IH : ∀ a', sz a' < sz (.app (.abs t) u) → ParSplitDiamondAt a')
    (ca : Coherent (.app (.abs t) u))
    (wa : Wf β (.app (.abs t) u)) {L : Finset ℕ} {t₁ u₁ : LTerm}
    (h1 : ∀ x ∉ L, ParSplit true β (openTerm t (.fvar x)) (openTerm t₁ (.fvar x)))
    (hu : ParSplit true .nil u u₁) (e : d₁ = openTerm t₁ u₁)
    (h₂ : ParSplit true β (.app (.abs t) u) d₂) : ChainParSplitJoin β .nil d₁ d₂ := by
  subst e
  have cu := ca.app_inv.2
  obtain ⟨Lc, hc⟩ := ca.app_inv.1.abs_inv
  have hA : argLab (.abs t) β = .nil := by simp [argLab, hβ]
  have wu : Wf .nil u := by have : Wf (argLab (.abs t) β) u := wa.2.2; rwa [hA] at this
  have wt : Wf β (.abs t) := wa.2.1
  have body : ∀ z ∉ Lc, ∀ {b₁ b₂ : LTerm},
      ParSplit true β (openTerm t (.fvar z)) b₁ → ParSplit true β (openTerm t (.fvar z)) b₂ →
      ChainParSplitJoin β (argLab (openTerm t (.fvar z)) β) b₁ b₂ := fun z hz _ _ k1 k2 =>
    IH _ (by rw [sz_openTerm]; simp only [sz]; omega) β _ _ (hc z hz)
      ((wf_openRec 0 z t β).2 wt.2) k1 k2
  cases h₂ with
  | tpos => exact absurd rfl hβ
  | dev hm h' => cases h' <;> exact absurd rfl hm
  | app _ h2t h2u =>
    obtain ⟨t₂, rfl, L₂, h2⟩ := h2t.abs_inv hβ
    rw [hA] at h2u
    fresh z ∉ L ∪ L₂ ∪ Lc ∪ LTerm.fv t₁ ∪ LTerm.fv t₂ with ⟨hz1, hz2, hz3, hz4, hz5⟩
    obtain ⟨y₁, y₂, j1, j2, s⟩ := body z hz3 (h1 z hz1) (h2 z hz2)
    obtain ⟨e₁, e₂, k1, k2, su⟩ := IH u (by simp only [sz]; omega) .nil _ _ cu wu hu h2u
    exact ⟨_, _, chainParSplit_subst hz4 j1 k1 (h1 z hz1).cc.2.1 hu.cc.2.1,
      chainParSplit_beta hβ hz5 j2 k2 h2t.cc.2.1 (h2 z hz2).cc.2.1 h2u.cc.2.1,
      sim_lsubst j1.coherent k1.coherent s su⟩
  | beta L₂ _ h2 hu2 =>
    fresh z ∉ L ∪ L₂ ∪ Lc ∪ LTerm.fv t₁ ∪ LTerm.fv _ with ⟨hz1, hz2, hz3, hz4, hz5⟩
    obtain ⟨y₁, y₂, j1, j2, s⟩ := body z hz3 (h1 z hz1) (h2 z hz2)
    obtain ⟨e₁, e₂, k1, k2, su⟩ := IH u (by simp only [sz]; omega) .nil _ _ cu wu hu hu2
    exact ⟨_, _, chainParSplit_subst hz4 j1 k1 (h1 z hz1).cc.2.1 hu.cc.2.1,
      chainParSplit_subst hz5 j2 k2 (h2 z hz2).cc.2.1 hu2.cc.2.1,
          sim_lsubst j1.coherent k1.coherent s su⟩

lemma ParSplitDiamondAt.nil {a : LTerm} (h : ParSplitDiamondAt a) {β : Lab} {d₁ : LTerm}
    (c : Coherent a) (w : Wf β a) (k1 : ParSplit true β a d₁) {d₂ : LTerm}
    (k2 : ParSplit true β a d₂) : ChainParSplitJoin β .nil d₁ d₂ :=
  (h β d₁ d₂ c w k1 k2).weaken (LabLe.nil_le _)

lemma ParSplitDiamondAt.nil_explicit {a : LTerm} (h : ParSplitDiamondAt a) {β : Lab} {d₁ : LTerm}
    (c : Coherent a) (w : Wf β a) (k1 : ParSplit true β a d₁) (d₂ : LTerm)
    (k2 : ParSplit true β a d₂) : ChainParSplitJoin β .nil d₁ d₂ :=
  h.nil c w k1 k2

lemma parSplit_D_left {ℓ : Lab} (hℓ : ℓ ≠ .T) {P P' y y' : LTerm} (hP : ParSplit true ℓ P P')
    (hy : ParSplit true .T y y') :
    ParSplit true (ℓ.cons false) (.app (.app .D P) y) (.app (.app .D P') y') :=
  have hβ := Lab.cons_ne_T false hℓ
  .app hβ (.app hβ (.D hβ) (cast_parSplit (piFst_cons_false hℓ).symm hP))
    (cast_parSplit (piSnd_cons_false hℓ).symm hy)

lemma parSplit_D_right {ℓ : Lab} (hℓ : ℓ ≠ .T) {P P' y y' : LTerm} (hy : ParSplit true .T y y')
    (hP : ParSplit true ℓ P P') :
    ParSplit true (ℓ.cons true) (.app (.app .D y) P) (.app (.app .D y') P') :=
  have hβ := Lab.cons_ne_T true hℓ
  .app hβ (.app hβ (.D hβ) (cast_parSplit (piFst_cons_true hℓ).symm hy))
    (cast_parSplit (piSnd_cons_true hℓ).symm hP)

lemma not_splitDev_r_cons_false {ℓ : Lab} (hℓ : ℓ ≠ .T) {M w : LTerm}
    (h : SplitDev true .r (ℓ.cons false) M w) : False := by
  obtain ⟨_, _, _, hh⟩ := h.r_inv
  rw [Lab.head_cons false hℓ] at hh
  cases hh

lemma not_splitDev_l_cons_true {ℓ : Lab} (hℓ : ℓ ≠ .T) {M w : LTerm}
    (h : SplitDev true .l (ℓ.cons true) M w) :
    False := by
  obtain ⟨_, _, _, hh⟩ := h.l_inv
  rw [Lab.head_cons true hℓ] at hh
  cases hh

theorem root_fbase {β : Lab} (hβ : β ≠ .T) {t t₁ u d₂ : LTerm}
    (IH : ∀ a', sz a' < sz (.app .F (.app (.app .D t) u)) → ParSplitDiamondAt a')
    (ca : Coherent (.app .F (.app (.app .D t) u))) (wa : Wf β (.app .F (.app (.app .D t) u)))
    (h1 : ParSplit true β t t₁) (h₂ : ParSplit true β (.app .F (.app (.app .D t) u)) d₂) :
    ChainParSplitJoin β .nil t₁ d₂ := by
  have hb := Lab.cons_ne_T false hβ
  have ct : Coherent t := ca.app_inv.2.app_inv.1.app_inv.2
  have cu : Coherent u := ca.app_inv.2.app_inv.2
  have wt : Wf β t := cast_wf (piFst_cons_false hβ) wa.2.2.2.1.2.2
  have ih := (IH t (by simp only [sz]; omega)).nil_explicit ct wt h1
  rcases parSplit_prj_inv false hβ h₂ with ⟨w, rfl, hw⟩ | hf
  · rcases parSplit_DD_inv hb hw with ⟨t₂, u₂, rfl, ht, hu⟩ | hl | hr
    · obtain ⟨y₁, y₂, j1, j2, s⟩ := ih _ (cast_parSplit (piFst_cons_false hβ) ht)
      exact ⟨y₁, y₂, j1, chainParSplit_fbase hβ j2 ht.cc.2.1 hu.cc.2.1, s⟩
    · cases hl with
      | lbase _ _ _ _ hx => exact ih _ (.app hβ (.F hβ) hx)
      | @lsplit _ γ _ P₀ P₁ R₀ R₁ _ _ _ _ h0 h1' =>
        obtain ⟨P₀', P₁', rfl, k0, k1⟩ := parSplit_split hβ h1
        obtain ⟨hp, w0, w1⟩ := wf_split hβ wt
        have cp := ct.pair_inv
        have virt : ∀ (j : Bool) (P P' R : LTerm), Coherent P → Wf (.fin (γ ++ [j])) P →
            sz P < sz P₀ + sz P₁ + 1 → ParSplit true (.fin (γ ++ [j])) P P' →
            SplitDev true .l (.fin (false :: γ ++ [j])) (.app (.app .D P) u) R →
            ChainParSplitJoin (.fin (γ ++ [j])) .nil P' (.app .F R) := fun j P P' R cP wP hs k hl =>
          (IH _ (by simp only [sz]; omega)).nil (.app .F (.app (.app .D cP) cu)) (wf_FD wP)
            (.dev (by decide) (.fbase (fin_ne _) k cu))
            (.app (fin_ne _) (.F (fin_ne _)) (.dev (by decide) hl))
        exact chainParSplitJoin_pair_split hβ hp (virt false _ _ _ cp.2.1 w0 (by omega) k0 h0)
          (virt true _ _ _ cp.2.2 w1 (by omega) k1 h1') h1.cc.2.1
          (chain_prj_split false hβ (h₂.wf wa)) h₂.cc.2.1
    · exact (not_splitDev_r_cons_false hβ hr).elim
  · cases hf with
    | fbase _ h2 _ => exact ih _ h2

lemma parSplit_prj_app (b : Bool) {β : Lab} (hβ : β ≠ .T) {x x' : LTerm}
    (h : ParSplit true (β.cons b) x x') : ParSplit true β (.app (prj b) x) (.app (prj b) x') := by
  cases b
  exacts [.app hβ (.F hβ) h, .app hβ (.S hβ) h]

lemma splitDev_split_inv (b : Bool) {β : Lab} {γ : List Bool} {P₀ P₁ w : LTerm}
    (h : SplitDev true (prjTag b) β (.app (prj b) (.pair (b :: γ) P₀ P₁)) w) :
    ∃ R₀ R₁, w = .pair γ R₀ R₁ ∧
      SplitDev true (prjTag b) (.fin (γ ++ [false])) (.app (prj b) P₀) R₀ ∧
      SplitDev true (prjTag b) (.fin (γ ++ [true])) (.app (prj b) P₁) R₁ := by
  cases b <;> cases h <;> exact ⟨_, _, rfl, ‹_›, ‹_›⟩

/-- The root cases `fsplit` / `ssplit`, uniformly in `b`. -/
theorem root_split (b : Bool) {β : Lab} (hβ : β ≠ .T) {γ : List Bool}
    {P₀ P₁ R₀ R₁ d₂ : LTerm}
    (IH : ∀ a', sz a' < sz (.app (prj b) (.pair (b :: γ) P₀ P₁)) → ParSplitDiamondAt a')
    (ca : Coherent (.app (prj b) (.pair (b :: γ) P₀ P₁)))
    (wa : Wf β (.app (prj b) (.pair (b :: γ) P₀ P₁))) (cd1 : Coherent (.pair γ R₀ R₁))
    (h0 : SplitDev true (prjTag b) (.fin (γ ++ [false])) (.app (prj b) P₀) R₀)
    (h1 : SplitDev true (prjTag b) (.fin (γ ++ [true])) (.app (prj b) P₁) R₁)
    (h₂ : ParSplit true β (.app (prj b) (.pair (b :: γ) P₀ P₁)) d₂) :
    ChainParSplitJoin β .nil (.pair γ R₀ R₁) d₂ := by
  have hb := Lab.cons_ne_T b hβ
  obtain ⟨hp0, w0, w1⟩ := wf_split hb (wf_prj.1 wa)
  have hp : Pre γ β := pre_of_pre_cons hβ hp0
  have cp := ca.app_inv.2.pair_inv
  have v : ∀ (j : Bool) (P R d : LTerm), Coherent P → Wf (.fin ((b :: γ) ++ [j])) P →
      sz P < sz P₀ + sz P₁ + 1 → SplitDev true (prjTag b) (.fin (γ ++ [j])) (.app (prj b) P) R →
      ParSplit true (.fin (γ ++ [j])) (.app (prj b) P) d →
        ChainParSplitJoin (.fin (γ ++ [j])) .nil R d :=
    fun j P R d cP wP hs hR hd => (IH (.app (prj b) P) (by simp only [sz]; omega)).nil
      (.app (coherent_prj b) cP) ((wf_prj (β := .fin (γ ++ [j]))).2 wP)
      (.dev (by cases b <;> decide) hR) hd
  rcases parSplit_prj_inv b hβ h₂ with ⟨w, rfl, hw⟩ | hf
  · obtain ⟨P₀', P₁', rfl, k0, k1⟩ := parSplit_split hb hw
    exact chainParSplitJoin_pair_split hβ hp
      (v false _ _ _ cp.2.1 w0 (by omega) h0 (parSplit_prj_app b (fin_ne _) k0))
      (v true _ _ _ cp.2.2 w1 (by omega) h1 (parSplit_prj_app b (fin_ne _) k1)) cd1
      (chain_prj_split b hβ (h₂.wf wa)) h₂.cc.2.1
  · obtain ⟨R₀', R₁', rfl, h0', h1'⟩ := splitDev_split_inv b hf
    exact chainParSplitJoin_pair_split hβ hp
      (v false _ _ _ cp.2.1 w0 (by omega) h0 (.dev (by cases b <;> decide) h0'))
      (v true _ _ _ cp.2.2 w1 (by omega) h1 (.dev (by cases b <;> decide) h1')) cd1
      (.refl ⟨h₂.wf wa, LabLe.nil_le _⟩) h₂.cc.2.1

/-- Lift a join under `D (F ·) y'` and contract the `LRule` redex. -/
theorem chainParSplit_lbase {sp : Bool} {β' ℓ : Lab} (hβ' : β' ≠ .T) {x y y' : LTerm}
    (h : ChainParSplit (β'.cons false) ℓ x y sp)
    (cx : Coherent x) (cy : Coherent y') (hc : Conv (erase (.app .S x)) (erase y')) :
    ChainParSplit (β'.cons false) .nil (.app (.app .D (.app .F x)) y') y sp := by
  obtain ⟨g, w, p⟩ := h
  have hβ := Lab.cons_ne_T false hβ'
  have w3 := Chain.appR hβ .D (by exact trivial)
    (cast_wc (piFst_cons_false hβ').symm (Chain.appR hβ' .F (by exact trivial) w cx)) (.app .F cx)
  have w4 := Chain.appL hβ w3 (.app .D (.app .F cx)) cy
      (cast_wf (piSnd_cons_false hβ').symm (wf_T _))
  have cg : Conv (erase (.app .S g)) (erase y') :=
    (conv_app .S (w.coherent cx) (.refl _) (reflTransGen_moveAll_conv w.moveAll cx)).symm.trans hc
  exact ⟨_, w4, .dev (by decide) (.lbase hβ (Lab.head_cons false hβ') cy cg p)⟩

/-- Lift a join under `D y' (S ·)` and contract the `RRule` redex. -/
theorem chainParSplit_rbase {sp : Bool} {β' ℓ : Lab} (hβ' : β' ≠ .T) {x y y' : LTerm}
    (h : ChainParSplit (β'.cons true) ℓ x y sp)
    (cx : Coherent x) (cy : Coherent y') (hc : Conv (erase (.app .F x)) (erase y')) :
    ChainParSplit (β'.cons true) .nil (.app (.app .D y') (.app .S x)) y sp := by
  obtain ⟨g, w, p⟩ := h
  have hβ := Lab.cons_ne_T true hβ'
  have w3 := Chain.appR hβ (.app .D cy)
      ⟨trivial, trivial, cast_wf (piFst_cons_true hβ').symm (wf_T _)⟩
    (cast_wc (piSnd_cons_true hβ').symm (Chain.appR hβ' .S (by exact trivial) w cx)) (.app .S cx)
  have cg : Conv (erase (.app .F g)) (erase y') :=
    (conv_app .F (w.coherent cx) (.refl _) (reflTransGen_moveAll_conv w.moveAll cx)).symm.trans hc
  exact ⟨_, w3.weaken (LabLe.nil_le _),
    .dev (by decide) (.rbase hβ (Lab.head_cons true hβ') cy cg p)⟩

theorem root_sbase {β : Lab} (hβ : β ≠ .T) {t u u₁ d₂ : LTerm}
    (IH : ∀ a', sz a' < sz (.app .S (.app (.app .D t) u)) → ParSplitDiamondAt a')
    (ca : Coherent (.app .S (.app (.app .D t) u))) (wa : Wf β (.app .S (.app (.app .D t) u)))
    (h1 : ParSplit true β u u₁) (h₂ : ParSplit true β (.app .S (.app (.app .D t) u)) d₂) :
    ChainParSplitJoin β .nil u₁ d₂ := by
  have hb := Lab.cons_ne_T true hβ
  have ct : Coherent t := ca.app_inv.2.app_inv.1.app_inv.2
  have cu : Coherent u := ca.app_inv.2.app_inv.2
  have wu : Wf β u := cast_wf (piSnd_cons_true hβ) wa.2.2.2.2
  have ih := (IH u (by simp only [sz]; omega)).nil_explicit cu wu h1
  rcases parSplit_prj_inv true hβ h₂ with ⟨w, rfl, hw⟩ | hf
  · rcases parSplit_DD_inv hb hw with ⟨t₂, u₂, rfl, ht, hu⟩ | hl | hr
    · obtain ⟨y₁, y₂, j1, j2, s⟩ := ih _ (cast_parSplit (piSnd_cons_true hβ) hu)
      exact ⟨y₁, y₂, j1, chainParSplit_sbase hβ j2 ht.cc.2.1 hu.cc.2.1, s⟩
    · exact (not_splitDev_l_cons_true hβ hl).elim
    · cases hr with
      | rbase _ _ _ _ hx => exact ih _ (.app hβ (.S hβ) hx)
      | @rsplit _ γ _ P₀ P₁ R₀ R₁ _ _ _ _ h0 h1' =>
        obtain ⟨P₀', P₁', rfl, k0, k1⟩ := parSplit_split hβ h1
        obtain ⟨hp, w0, w1⟩ := wf_split hβ wu
        have cp := cu.pair_inv
        have virt : ∀ (j : Bool) (P P' R : LTerm), Coherent P → Wf (.fin (γ ++ [j])) P →
            sz P < sz P₀ + sz P₁ + 1 → ParSplit true (.fin (γ ++ [j])) P P' →
            SplitDev true .r (.fin (true :: γ ++ [j])) (.app (.app .D t) P) R →
            ChainParSplitJoin (.fin (γ ++ [j])) .nil P' (.app .S R) := fun j P P' R cP wP hs k hl =>
          (IH _ (by simp only [sz]; omega)).nil (.app .S (.app (.app .D ct) cP)) (wf_SD wP)
            (.dev (by decide) (.sbase (fin_ne _) ct k))
            (.app (fin_ne _) (.S (fin_ne _)) (.dev (by decide) hl))
        exact chainParSplitJoin_pair_split hβ hp (virt false _ _ _ cp.2.1 w0 (by omega) k0 h0)
          (virt true _ _ _ cp.2.2 w1 (by omega) k1 h1') h1.cc.2.1
          (chain_prj_split true hβ (h₂.wf wa)) h₂.cc.2.1
  · cases hf with
    | sbase _ _ h2 => exact ih _ h2

theorem root_lbase {β : Lab} (hβ : β ≠ .T) (hh : β.head = some false) {x x₁ y d₂ : LTerm}
    (IH : ∀ a', sz a' < sz (.app (.app .D (.app .F x)) y) → ParSplitDiamondAt a')
    (ca : Coherent (.app (.app .D (.app .F x)) y)) (wa : Wf β (.app (.app .D (.app .F x)) y))
    (hc : Conv (erase (.app .S x)) (erase y)) (h1 : ParSplit true β x x₁)
    (h₂ : ParSplit true β (.app (.app .D (.app .F x)) y) d₂) : ChainParSplitJoin β .nil x₁ d₂ := by
  obtain ⟨β', hβ', rfl⟩ : ∃ β' : Lab, β' ≠ .T ∧ β = β'.cons false :=
    ⟨_, Lab.tail_ne_T hβ, (Lab.cons_tail hβ hh).symm⟩
  have cx : Coherent x := ca.app_inv.1.app_inv.2.app_inv.2
  have cy : Coherent y := ca.app_inv.2
  have wx : Wf (β'.cons false) x := (cast_wf (piFst_cons_false hβ') wa.2.1.2.2).2.2
  have ih := (IH x (by simp only [sz]; omega)).nil_explicit cx wx h1
  rcases parSplit_DD_inv hβ h₂ with ⟨P', y', rfl, hP, hy⟩ | hl | hr
  · have hy : ParSplit true .T y y' := cast_parSplit (piSnd_cons_false hβ') hy
    rcases parSplit_prj_inv false hβ' (cast_parSplit (piFst_cons_false hβ') hP) with
        ⟨x', rfl, hx⟩ | hf
    · obtain ⟨y₁, y₂, j1, j2, s⟩ := ih _ hx
      exact ⟨y₁, y₂, j1, chainParSplit_lbase hβ' j2 hx.cc.2.1 hy.cc.2.1
        ((conv_app .S hx.cc.2.1 (.refl _) hx.conv).symm.trans (hc.trans hy.conv)), s⟩
    · cases hf with
      | @fbase _ v _ w _ hv _ =>
        have cv : Coherent v := cx.app_inv.1.app_inv.2
        have cw : Coherent w := cx.app_inv.2
        exact ih _ (parSplit_D_left hβ' hv (.tpos cw hy.cc.2.1
          ((LRSystem.redLR_conv (.snd (erase_lc cv.lc) (erase_lc cw.lc))).symm.trans
            (hc.trans hy.conv))))
      | @fsplit _ γ xa xb R₀ R₁ _ _ _ h0 h1' =>
        obtain ⟨xa', xb', rfl, k0, k1⟩ := parSplit_split hβ h1
        obtain ⟨hpre, w0, w1⟩ := wf_split hβ wx
        have cp := cx.pair_inv
        have virt : ∀ (j : Bool) (X X' R : LTerm), Coherent X → Wf (.fin (false :: (γ ++ [j]))) X →
            sz X < sz xa + sz xb + 1 → Conv (erase X) (erase xa) →
            ParSplit true (.fin (false :: (γ ++ [j]))) X X' →
            SplitDev true .f (.fin (γ ++ [j])) (.app .F X) R →
            ChainParSplitJoin (.fin (false :: (γ ++ [j]))) .nil X' (.app (.app .D R) y') :=
          fun j X X' R cX wX hs cvX k hR => (IH _ (by simp only [sz]; omega)).nil
            (.app (.app .D (.app .F cX)) cy) (wf_DF wX)
            (.dev (by decide) (.lbase (fin_ne _) (by simp [Lab.head]) cy
              ((conv_app .S cp.2.1 (.refl _) cvX).trans hc) k))
            (parSplit_D_left (fin_ne _) (.dev (by decide) hR) hy)
        exact chainParSplitJoin_pair_split hβ hpre
            (virt false _ _ _ cp.2.1 w0 (by omega) (.refl _) k0 h0)
          (virt true _ _ _ cp.2.2 w1 (by omega) cp.1.symm k1 h1') h1.cc.2.1
          (chain_D_split_left hβ' (h₂.wf wa)) h₂.cc.2.1
  · cases hl with
    | lbase _ _ _ _ hx2 => exact ih _ hx2
  · exact (not_splitDev_r_cons_false hβ' hr).elim

theorem root_lsplit {β : Lab} (hβ : β ≠ .T) (hh : β.head = some false) {γ : List Bool}
    {P₀ P₁ y R₀ R₁ d₂ : LTerm}
    (IH : ∀ a', sz a' < sz (.app (.app .D (.pair γ P₀ P₁)) y) → ParSplitDiamondAt a')
    (ca : Coherent (.app (.app .D (.pair γ P₀ P₁)) y))
    (wa : Wf β (.app (.app .D (.pair γ P₀ P₁)) y)) (cd1 : Coherent (.pair (false :: γ) R₀ R₁))
    (h0 : SplitDev true .l (.fin (false :: γ ++ [false])) (.app (.app .D P₀) y) R₀)
    (h1 : SplitDev true .l (.fin (false :: γ ++ [true])) (.app (.app .D P₁) y) R₁)
    (h₂ : ParSplit true β (.app (.app .D (.pair γ P₀ P₁)) y) d₂) :
    ChainParSplitJoin β .nil (.pair (false :: γ) R₀ R₁) d₂ := by
  obtain ⟨β', hβ', rfl⟩ : ∃ β' : Lab, β' ≠ .T ∧ β = β'.cons false :=
    ⟨_, Lab.tail_ne_T hβ, (Lab.cons_tail hβ hh).symm⟩
  have cp := ca.app_inv.1.app_inv.2.pair_inv
  have cy : Coherent y := ca.app_inv.2
  obtain ⟨hp0, w0, w1⟩ := wf_split hβ' (cast_wf (piFst_cons_false hβ') wa.2.1.2.2)
  have hpre : Pre (false :: γ) (β'.cons false) := pre_cons_of_pre hβ' hp0
  have v : ∀ (j : Bool) (P R d : LTerm), Coherent P → Wf (.fin (γ ++ [j])) P →
      sz P < sz P₀ + sz P₁ + 1 → SplitDev true .l (.fin (false :: γ ++ [j]))
          (.app (.app .D P) y) R →
      ParSplit true (.fin (false :: γ ++ [j])) (.app (.app .D P) y) d →
      ChainParSplitJoin (.fin (false :: γ ++ [j])) .nil R d :=
    fun j P R d cP wP hs hR hd => (IH _ (by simp only [sz]; omega)).nil (.app (.app .D cP) cy)
      (wf_DP wP) (.dev (by decide) hR) hd
  rcases parSplit_DD_inv hβ h₂ with ⟨P', y', rfl, hP, hy⟩ | hl | hr
  · obtain ⟨P₀', P₁', rfl, k0, k1⟩ := parSplit_split hβ' (cast_parSplit (piFst_cons_false hβ') hP)
    have hy : ParSplit true .T y y' := cast_parSplit (piSnd_cons_false hβ') hy
    exact chainParSplitJoin_pair_split hβ hpre
        (v false _ _ _ cp.2.1 w0 (by omega) h0 (parSplit_D_left (fin_ne _) k0 hy))
      (v true _ _ _ cp.2.2 w1 (by omega) h1 (parSplit_D_left (fin_ne _) k1 hy)) cd1
      (chain_D_split_left hβ' (h₂.wf wa)) h₂.cc.2.1
  · cases hl with
    | lsplit _ _ _ _ h0' h1' =>
      exact chainParSplitJoin_pair_split hβ hpre
          (v false _ _ _ cp.2.1 w0 (by omega) h0 (.dev (by decide) h0'))
        (v true _ _ _ cp.2.2 w1 (by omega) h1 (.dev (by decide) h1')) cd1
        (.refl ⟨h₂.wf wa, LabLe.nil_le _⟩) h₂.cc.2.1
  · exact (not_splitDev_r_cons_false hβ' hr).elim

theorem root_rbase {β : Lab} (hβ : β ≠ .T) (hh : β.head = some true) {x x₁ y d₂ : LTerm}
    (IH : ∀ a', sz a' < sz (.app (.app .D y) (.app .S x)) → ParSplitDiamondAt a')
    (ca : Coherent (.app (.app .D y) (.app .S x))) (wa : Wf β (.app (.app .D y) (.app .S x)))
    (hc : Conv (erase (.app .F x)) (erase y)) (h1 : ParSplit true β x x₁)
    (h₂ : ParSplit true β (.app (.app .D y) (.app .S x)) d₂) : ChainParSplitJoin β .nil x₁ d₂ := by
  obtain ⟨β', hβ', rfl⟩ : ∃ β' : Lab, β' ≠ .T ∧ β = β'.cons true :=
    ⟨_, Lab.tail_ne_T hβ, (Lab.cons_tail hβ hh).symm⟩
  have cx : Coherent x := ca.app_inv.2.app_inv.2
  have cy : Coherent y := ca.app_inv.1.app_inv.2
  have wx : Wf (β'.cons true) x := (cast_wf (piSnd_cons_true hβ') wa.2.2).2.2
  have ih := (IH x (by simp only [sz]; omega)).nil_explicit cx wx h1
  rcases parSplit_DD_inv hβ h₂ with ⟨P', z', rfl, hP, hz⟩ | hl | hr
  · have hP : ParSplit true .T y P' := cast_parSplit (piFst_cons_true hβ') hP
    rcases parSplit_prj_inv true hβ' (cast_parSplit (piSnd_cons_true hβ') hz) with
        ⟨x', rfl, hx⟩ | hf
    · obtain ⟨y₁, y₂, j1, j2, s⟩ := ih _ hx
      exact ⟨y₁, y₂, j1, chainParSplit_rbase hβ' j2 hx.cc.2.1 hP.cc.2.1
        ((conv_app .F hx.cc.2.1 (.refl _) hx.conv).symm.trans (hc.trans hP.conv)), s⟩
    · cases hf with
      | @sbase _ v w _ _ _ hw =>
        have cv : Coherent v := cx.app_inv.1.app_inv.2
        have cw : Coherent w := cx.app_inv.2
        exact ih _ (parSplit_D_right hβ' (.tpos cv hP.cc.2.1
          ((LRSystem.redLR_conv (.fst (erase_lc cv.lc) (erase_lc cw.lc))).symm.trans
            (hc.trans hP.conv)))
          hw)
      | @ssplit _ γ xa xb R₀ R₁ _ _ _ h0 h1' =>
        obtain ⟨xa', xb', rfl, k0, k1⟩ := parSplit_split hβ h1
        obtain ⟨hpre, w0, w1⟩ := wf_split hβ wx
        have cp := cx.pair_inv
        have virt : ∀ (j : Bool) (X X' R : LTerm), Coherent X → Wf (.fin (true :: (γ ++ [j]))) X →
            sz X < sz xa + sz xb + 1 → Conv (erase X) (erase xa) →
            ParSplit true (.fin (true :: (γ ++ [j]))) X X' →
            SplitDev true .s (.fin (γ ++ [j])) (.app .S X) R →
            ChainParSplitJoin (.fin (true :: (γ ++ [j]))) .nil X' (.app (.app .D P') R) :=
          fun j X X' R cX wX hs cvX k hR => (IH _ (by simp only [sz]; omega)).nil
            (.app (.app .D cy) (.app .S cX)) (wf_DS wX)
            (.dev (by decide) (.rbase (fin_ne _) (by simp [Lab.head]) cy
              ((conv_app .F cp.2.1 (.refl _) cvX).trans hc) k))
            (parSplit_D_right (fin_ne _) hP (.dev (by decide) hR))
        exact chainParSplitJoin_pair_split hβ hpre
            (virt false _ _ _ cp.2.1 w0 (by omega) (.refl _) k0 h0)
          (virt true _ _ _ cp.2.2 w1 (by omega) cp.1.symm k1 h1') h1.cc.2.1
          (chain_D_split_right hβ' (h₂.wf wa)) h₂.cc.2.1
  · exact (not_splitDev_l_cons_true hβ' hl).elim
  · cases hr with
    | rbase _ _ _ _ hx2 => exact ih _ hx2

theorem root_rsplit {β : Lab} (hβ : β ≠ .T) (hh : β.head = some true) {γ : List Bool}
    {P₀ P₁ y R₀ R₁ d₂ : LTerm}
    (IH : ∀ a', sz a' < sz (.app (.app .D y) (.pair γ P₀ P₁)) → ParSplitDiamondAt a')
    (ca : Coherent (.app (.app .D y) (.pair γ P₀ P₁)))
    (wa : Wf β (.app (.app .D y) (.pair γ P₀ P₁))) (cd1 : Coherent (.pair (true :: γ) R₀ R₁))
    (h0 : SplitDev true .r (.fin (true :: γ ++ [false])) (.app (.app .D y) P₀) R₀)
    (h1 : SplitDev true .r (.fin (true :: γ ++ [true])) (.app (.app .D y) P₁) R₁)
    (h₂ : ParSplit true β (.app (.app .D y) (.pair γ P₀ P₁)) d₂) :
    ChainParSplitJoin β .nil (.pair (true :: γ) R₀ R₁) d₂ := by
  obtain ⟨β', hβ', rfl⟩ : ∃ β' : Lab, β' ≠ .T ∧ β = β'.cons true :=
    ⟨_, Lab.tail_ne_T hβ, (Lab.cons_tail hβ hh).symm⟩
  have cp := ca.app_inv.2.pair_inv
  have cy : Coherent y := ca.app_inv.1.app_inv.2
  obtain ⟨hp0, w0, w1⟩ := wf_split hβ' (cast_wf (piSnd_cons_true hβ') wa.2.2)
  have hpre : Pre (true :: γ) (β'.cons true) := pre_cons_of_pre hβ' hp0
  have v : ∀ (j : Bool) (P R d : LTerm), Coherent P → Wf (.fin (γ ++ [j])) P →
      sz P < sz P₀ + sz P₁ + 1 → SplitDev true .r (.fin (true :: γ ++ [j])) (.app (.app .D y) P) R →
      ParSplit true (.fin (true :: γ ++ [j])) (.app (.app .D y) P) d →
      ChainParSplitJoin (.fin (true :: γ ++ [j])) .nil R d :=
    fun j P R d cP wP hs hR hd => (IH _ (by simp only [sz]; omega)).nil (.app (.app .D cy) cP)
      (wf_DQ wP) (.dev (by decide) hR) hd
  rcases parSplit_DD_inv hβ h₂ with ⟨P', z', rfl, hP, hz⟩ | hl | hr
  · obtain ⟨P₀', P₁', rfl, k0, k1⟩ := parSplit_split hβ' (cast_parSplit (piSnd_cons_true hβ') hz)
    have hP : ParSplit true .T y P' := cast_parSplit (piFst_cons_true hβ') hP
    exact chainParSplitJoin_pair_split hβ hpre
        (v false _ _ _ cp.2.1 w0 (by omega) h0 (parSplit_D_right (fin_ne _) hP k0))
      (v true _ _ _ cp.2.2 w1 (by omega) h1 (parSplit_D_right (fin_ne _) hP k1)) cd1
      (chain_D_split_right hβ' (h₂.wf wa)) h₂.cc.2.1
  · exact (not_splitDev_l_cons_true hβ' hl).elim
  · cases hr with
    | rsplit _ _ _ _ h0' h1' =>
      exact chainParSplitJoin_pair_split hβ hpre
          (v false _ _ _ cp.2.1 w0 (by omega) h0 (.dev (by decide) h0'))
        (v true _ _ _ cp.2.2 w1 (by omega) h1 (.dev (by decide) h1')) cd1
        (.refl ⟨h₂.wf wa, LabLe.nil_le _⟩) h₂.cc.2.1

theorem root_dev {β : Lab} (hβ : β ≠ .T) {m : Tag} {a d₁ d₂ : LTerm}
    (IH : ∀ a', sz a' < sz a → ParSplitDiamondAt a') (ca : Coherent a) (wa : Wf β a)
    (h₁ : SplitDev true m β a d₁) (hm : m ≠ .tm) (h₂ : ParSplit true β a d₂) :
    ChainParSplitJoin β .nil d₁ d₂ := by
  have cd1 := h₁.cc.2.1
  cases h₁ with
  | tpos | fvar | D | F | S | abs | app | pair | beta | dev => exact absurd rfl hm
  | fbase _ h1 _ => exact root_fbase hβ IH ca wa h1 h₂
  | fsplit _ _ _ h0 h1 => exact root_split false hβ IH ca wa cd1 h0 h1 h₂
  | sbase _ _ h1 => exact root_sbase hβ IH ca wa h1 h₂
  | ssplit _ _ _ h0 h1 => exact root_split true hβ IH ca wa cd1 h0 h1 h₂
  | lbase _ hh _ hc h1 => exact root_lbase hβ hh IH ca wa hc h1 h₂
  | lsplit _ _ hh _ h0 h1 => exact root_lsplit hβ hh IH ca wa cd1 h0 h1 h₂
  | rbase _ hh _ hc h1 => exact root_rbase hβ hh IH ca wa hc h1 h₂
  | rsplit _ _ hh _ h0 h1 => exact root_rsplit hβ hh IH ca wa cd1 h0 h1 h₂

/-! ## The induction -/

lemma argLab_root {β : Lab} (hβ : β ≠ .T) {t u : LTerm} (ht : t ≠ .D) :
    argLab (.app t u) β = .nil := by
  cases t <;> simp_all [argLab]

lemma dev_argLab {β : Lab} (hβ : β ≠ .T) {m : Tag} (hm : m ≠ .tm) {a c : LTerm}
    (h : SplitDev true m β a c) : argLab a β = .nil := by
  cases h <;> first | exact absurd rfl hm | simp [argLab, hβ]

lemma parSplit_D_inv {β : Lab} (hβ : β ≠ .T) {w : LTerm} (h : ParSplit true β .D w) : w = .D := by
  cases h with
  | tpos => exact absurd rfl hβ
  | D => rfl
  | dev hm h' => cases h' <;> exact absurd rfl hm

theorem parSplitDiamondAt_step (a : LTerm) (IH : ∀ a', sz a' < sz a → ParSplitDiamondAt a') :
    ParSplitDiamondAt a := by
  intro β d₁ d₂ ca wa h₁ h₂
  by_cases hβ : β = .T
  · subst hβ
    exact chainParSplitJoin_T h₁.cc.2.1 h₂.cc.2.1 (h₁.conv.symm.trans h₂.conv)
  have ws2 : ChainTerm β (argLab a β) d₂ := ⟨h₂.wf wa, h₂.argLab_le hβ⟩
  have cd1 := h₁.cc.2.1
  have cd2 := h₂.cc.2.1
  cases h₁ with
  | tpos => exact absurd rfl hβ
  | fvar | D | F | S =>
    cases h₂ with
    | dev hm h' => cases h' <;> exact absurd rfl hm
    | _ => first | exact absurd rfl hβ | exact chainParSplitJoin_refl ws2 ca
  | abs L t t₁ _ h1 =>
    obtain ⟨t₂, rfl, L₂, h2⟩ := h₂.abs_inv hβ
    obtain ⟨Lc, hc⟩ := ca.abs_inv
    fresh z ∉ L ∪ L₂ ∪ Lc ∪ LTerm.fv t ∪ LTerm.fv t₁ ∪ LTerm.fv t₂ with ⟨hz1, hz2, hz3, -, hz5, hz6⟩
    have co := hc z hz3
    have wo : Wf β (openTerm t (.fvar z)) := (wf_openRec 0 z t β).2 wa.2
    obtain ⟨y₁, y₂, j1, j2, sm⟩ := (IH _ (by rw [sz_openTerm]; simp [sz]) β _ _ co wo (h1 z hz1)
      (h2 z hz2)).weaken (LabLe.nil_le _)
    have e : argLab (.abs t) β = .nil := by simp [argLab, hβ]
    rw [e]
    exact ⟨_, _, chainParSplit_abs hβ hz5 j1 (h1 z hz1).cc.2.1,
      chainParSplit_abs hβ hz6 j2 (h2 z hz2).cc.2.1,
      .inr (simP_abs_close hβ j1.coherent j2.coherent.lc sm)⟩
  | @pair _ α a₀ a₁ b₀ b₁ _ _ c2 ha1 hb1 =>
    cases h₂ with
    | tpos => exact absurd rfl hβ
    | dev hm h' => cases h' <;> exact absurd rfl hm
    | pair _ _ c2' ha2 hb2 =>
      have cp := ca.pair_inv
      have hp : Pre α β := wa.1.resolve_left hβ
      obtain ⟨y₁, y₂, j1, j2, s1⟩ := (IH a₀ (by simp only [sz]; omega) _ _ _ cp.2.1 wa.2.1 ha1
        ha2).weaken (LabLe.nil_le _)
      obtain ⟨z₁, z₂, k1, k2, s2⟩ := (IH b₀ (by simp only [sz]; omega) _ _ _ cp.2.2 wa.2.2 hb1
        hb2).weaken (LabLe.nil_le _)
      have e : argLab (.pair α a₀ b₀) β = .nil := by simp [argLab, hβ]
      rw [e]
      have J1 := chainParSplit_pair hβ hp j1 k1 cd1
      have J2 := chainParSplit_pair hβ hp j2 k2 cd2
      exact ⟨_, _, J1, J2, sim_pair hβ J1.coherent J2.coherent s1 s2⟩
  | @app _ t t₁ u u₁ _ h1t h1u =>
    cases h₂ with
    | tpos => exact absurd rfl hβ
    | app _ h2t h2u =>
      have ct := ca.app_inv.1
      have cu := ca.app_inv.2
      by_cases hD : t = .D
      · subst hD
        obtain rfl := parSplit_D_inv hβ h1t
        obtain rfl := parSplit_D_inv hβ h2t
        exact chainParSplitJoin_appD hβ
            (IH u (by simp only [sz]; omega) _ _ _ cu wa.2.2 h1u h2u) cd1.app_inv.2 cd2.app_inv.2
      · rw [argLab_root hβ hD]
        exact chainParSplitJoin_app hβ (IH t (by simp only [sz]; omega) β _ _ ct wa.2.1 h1t h2t)
          (IH u (by simp only [sz]; omega) _ _ _ cu wa.2.2 h1u h2u) cd1.app_inv.1 cd2.app_inv.1
          cd1.app_inv.2 cd2.app_inv.2
    | beta L _ h2 hu2 =>
      simp only [argLab, hβ, ite_false]
      exact (root_beta hβ IH ca wa h2 hu2 rfl (.app hβ h1t h1u)).symm
    | dev hm h' =>
      rw [dev_argLab hβ hm h']
      exact (root_dev hβ IH ca wa h' hm (.app hβ h1t h1u)).symm
  | beta L _ h1 hu =>
    simp only [argLab, hβ, ite_false]
    exact root_beta hβ IH ca wa h1 hu rfl h₂
  | dev hm h' =>
    rw [dev_argLab hβ hm h']
    exact root_dev hβ IH ca wa h' hm h₂

/-- `parSplitDiamondAt_all` with fuel `n` bounding `sz a`. -/
theorem parSplitDiamondAt_aux : ∀ (n : ℕ) (a : LTerm), sz a ≤ n → ParSplitDiamondAt a := by
  intro n
  induction n with
  | zero => intro a ha; exact parSplitDiamondAt_step a (fun a' h' => absurd h' (by omega))
  | succ n ih => intro a ha; exact parSplitDiamondAt_step a (fun a' h' => ih a' (by omega))

/-- `ParSplitDiamondAt` holds at every term. -/
theorem parSplitDiamondAt_all (a : LTerm) : ParSplitDiamondAt a :=
  parSplitDiamondAt_aux _ a le_rfl

/-- **The diamond of `ParSplit true`**: two `ParSplit true β` developments of a coherent `Wf β`
term `a` are joined by `ChainParSplitJoin` with head bound `argLab a β`. -/
theorem parSplit_diamond {β : Lab} {a d₁ d₂ : LTerm} (ca : Coherent a) (wa : Wf β a)
    (h1 : ParSplit true β a d₁) (h2 : ParSplit true β a d₂) :
    ChainParSplitJoin β (argLab a β) d₁ d₂ :=
  parSplitDiamondAt_all a β d₁ d₂ ca wa h1 h2

end ParPlus

end SPEta
