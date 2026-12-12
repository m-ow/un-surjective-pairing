import SPEta.Labelled.System

/-!
# Renaming of free variables in labelled terms

Locally nameless bookkeeping. A step under `λ` is given for all fresh variables (cofinite
quantification), so a proof that *builds* a step under `λ` from a step for one fresh variable needs
that steps are invariant under renaming a free variable. This file proves that for `~` (`Sim`,
`SimP`), the four `NormRule` rules and steps in context, and the opening/closing lemmas that go with
it. `ψ` is `erase`.

## Main results

* `rn z y`: rename the free variable `z` to `y`; it commutes with opening, keeps local closure and
  argument labels, and acts on `ψ` as `substVar z (fvar y)`;
* `SimP.rn`, `Sim.rn`, `XTree.rn`, `normRule_rn`, `CStep.rn`: `~`, the `x`-trees of `EtaN`, the
  `NormRule` rules and steps in context are invariant under renaming;
* `openRec_closeRec`: opening the closure of `z` in a locally closed term at `y` renames `z` to `y`;
* `cStep_lc`, `normStep_lc`: a step in context of a rule that keeps local closure keeps it; in
  particular `NormStepAt` steps do.
-/

namespace SPEta

open PreTerm (openTerm closeRec openRec_lc openRec_fvar_cancel)

set_option autoImplicit false

namespace LabRename

open LabTerm LTerm LabSys

/-! ## Renaming -/

/-- Rename the free variable `z` to `y`. -/
def rn (z y : ℕ) : LTerm → LTerm
  | .fvar w => if w = z then .fvar y else .fvar w
  | .abs t => .abs (rn z y t)
  | .app t u => .app (rn z y t) (rn z y u)
  | .pair α a b => .pair α (rn z y a) (rn z y b)
  | t => t

attribute [local grind =] rn LTerm.openRec erase substVar LTerm.fv

lemma rn_openRec (z y : ℕ) (s t : LTerm) (k : ℕ) :
    rn z y (LTerm.openRec k s t) = LTerm.openRec k (rn z y s) (rn z y t) := by
  induction t generalizing k <;> grind

lemma rn_fvar_ne {z y x : ℕ} (h : x ≠ z) : rn z y (.fvar x) = .fvar x := by
  simp [rn, h]

lemma rn_openTerm {z y x : ℕ} (h : x ≠ z) (t : LTerm) :
    rn z y (openTerm t (.fvar x)) = openTerm (rn z y t) (.fvar x) := by
  unfold LTerm.openTerm; rw [rn_openRec, rn_fvar_ne h]

lemma rn_lc (z y : ℕ) {t : LTerm} (ht : t.lc) : (rn z y t).lc := by
  induction ht with
  | fvar w => by_cases h : w = z <;> simp [rn, h] <;> exact .fvar _
  | D => exact .D
  | F => exact .F
  | S => exact .S
  | abs L t _ ih =>
    refine .abs (L ∪ {z}) _ (fun x hx => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [← rn_openTerm hx.2]
    exact ih x hx.1
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | pair α _ _ ih1 ih2 => exact .pair α ih1 ih2

lemma erase_rn (z y : ℕ) (t : LTerm) : erase (rn z y t) = substVar z (.fvar y) (erase t) := by
  induction t <;> grind

lemma conv_rn (z y : ℕ) {t t' : LTerm} (h : Conv (erase t) (erase t')) :
    Conv (erase (rn z y t)) (erase (rn z y t')) := by
  rw [erase_rn, erase_rn]; exact LRSystem.Conv.substVar_of_lc z (.fvar y) h

lemma argLab_rn (z y : ℕ) (β : Lab) : ∀ t : LTerm, argLab (rn z y t) β = argLab t β
  | .bvar _ => rfl
  | .fvar w => by by_cases h : w = z <;> simp [rn, h, argLab]
  | .abs _ => rfl
  | .D | .F | .S => rfl
  | .pair _ _ _ => rfl
  | .app (.bvar _) _ => rfl
  | .app (.fvar w) _ => by by_cases h : w = z <;> simp [rn, h, argLab]
  | .app (.abs _) _ => rfl
  | .app (.app _ _) _ => rfl
  | .app .D _ => rfl
  | .app .F _ => rfl
  | .app .S _ => rfl
  | .app (.pair _ _ _) _ => rfl

lemma rn_notMem {z y : ℕ} {t : LTerm} (h : z ∉ LTerm.fv t) : rn z y t = t := by
  induction t <;> grind

lemma fv_rn {z y x : ℕ} (hxy : x ≠ y) {t : LTerm} (h : x ∉ LTerm.fv t) :
    x ∉ LTerm.fv (rn z y t) := by
  induction t <;> grind

/-- Opening at a fresh `z`, then renaming `z` to `y`, is opening at `y`. -/
lemma rn_openTerm_fresh {z y : ℕ} {t : LTerm} (h : z ∉ LTerm.fv t) :
    rn z y (openTerm t (.fvar z)) = openTerm t (.fvar y) := by
  unfold LTerm.openTerm; rw [rn_openRec, rn_notMem h]; simp [rn]

/-! ## Invariance of `~`, `x`-trees and the `NormRule` rules -/

lemma coherent_rn (z y : ℕ) {t : LTerm} (ht : Coherent t) : Coherent (rn z y t) := by
  induction ht with
  | fvar w => by_cases h : w = z <;> simp [rn, h] <;> exact .fvar _
  | D => exact .D
  | F => exact .F
  | S => exact .S
  | abs L t _ ih =>
    refine .abs (L ∪ {z}) _ (fun x hx => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [← rn_openTerm hx.2]; exact ih x hx.1
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | pair hc _ _ ih1 ih2 => exact .pair (conv_rn z y hc) ih1 ih2

lemma SimP.rn (z y : ℕ) {β : Lab} {t t' : LTerm} (h : SimP β t t') :
    SimP β (LabRename.rn z y t) (LabRename.rn z y t') := by
  induction h with
  | tpos h1 h2 h3 => exact .tpos (coherent_rn z y h1) (coherent_rn z y h2) (conv_rn z y h3)
  | fvar w hβ => by_cases h : w = z <;> simp [LabRename.rn, h] <;> exact .fvar _ hβ
  | D hβ => exact .D hβ
  | F hβ => exact .F hβ
  | S hβ => exact .S hβ
  | abs L t t' hβ _ ih =>
    refine .abs (L ∪ {z}) _ _ hβ (fun x hx => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [← rn_openTerm hx.2, ← rn_openTerm hx.2]
    exact ih x hx.1
  | app hβ _ _ ih1 ih2 =>
    refine .app hβ ih1 ?_
    rw [argLab_rn]; exact ih2
  | pair hβ c1 c2 _ _ ih1 ih2 => exact .pair hβ (conv_rn z y c1) (conv_rn z y c2) ih1 ih2

lemma Sim.rn (z y : ℕ) {β : Lab} {t t' : LTerm} (h : Sim β t t') :
    Sim β (LabRename.rn z y t) (LabRename.rn z y t') := by
  rcases h with rfl | h
  · exact .inl rfl
  · exact .inr (SimP.rn z y h)

lemma XTree.rn {z y x : ℕ} (hz : x ≠ z) {ℓ : Lab} {m : LTerm} (h : XTree x ℓ m) :
    XTree x ℓ (LabRename.rn z y m) := by
  induction h with
  | var => rw [rn_fvar_ne hz]; exact .var
  | tconv h1 h2 h3 =>
    refine .tconv h1 (rn_lc z y h2) ?_
    rw [erase_rn]
    have := LRSystem.Conv.substVar_of_lc z (.fvar y) h3
    simpa [substVar, hz] using this
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2

lemma normRule_rn (z y : ℕ) {β : Lab} {t t' : LTerm} (h : NormRule β t t') :
    NormRule β (rn z y t) (rn z y t') := by
  rcases h with (h | h | h) | h
  · cases h with
    | mk i hp => cases i <;> exact .inl (.inl (.mk _ hp))
  · cases h; exact .inl (.inr (.inl .mk))
  · cases h; exact .inl (.inr (.inr .mk))
  · cases h with
    | mk L hn hx =>
      refine .inr (.mk (L ∪ {z, y}) (rn_lc z y hn) (fun x hxL => ?_))
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hxL
      obtain ⟨h1, h2, h3⟩ := hx x hxL.1
      refine ⟨fv_rn hxL.2.2 h1, ?_, ?_⟩
      · rw [← rn_openTerm hxL.2.1]; exact Sim.rn z y h2
      · rw [← rn_openTerm hxL.2.1, ← rn_openTerm hxL.2.1, argLab_rn]
        exact XTree.rn hxL.2.1 h3

/-- Steps in context are invariant under renaming, for rules that are. -/
lemma CStep.rn {r : Lab → LTerm → LTerm → Prop} (z y : ℕ)
    (hr : ∀ β t t', r β t t' → r β (LabRename.rn z y t) (LabRename.rn z y t')) :
    ∀ {β : Lab} {t t' : LTerm}, CStep r β t t' →
      CStep r β (LabRename.rn z y t) (LabRename.rn z y t') := by
  intro β t t' h
  induction h with
  | root hβ h => exact .root hβ (hr _ _ _ h)
  | abs L t t' _ ih =>
    refine .abs (L ∪ {z}) _ _ (fun x hx => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [← rn_openTerm hx.2, ← rn_openTerm hx.2]
    exact ih x hx.1
  | appL _ ih => exact .appL ih
  | appR _ ih => refine .appR ?_; rw [argLab_rn]; exact ih
  | pairL _ ih => exact .pairL ih
  | pairR _ ih => exact .pairR ih

lemma normStep_rn (z y : ℕ) {β : Lab} {t t' : LTerm} (h : NormStepAt β t t') :
    NormStepAt β (rn z y t) (rn z y t') :=
  CStep.rn z y (fun _ _ _ h => normRule_rn z y h) h

/-! ## Closing -/

/-- Replace the free variable `z` by the bound index `k`. -/
def closeRec (k z : ℕ) : LTerm → LTerm
  | .fvar w => if w = z then .bvar k else .fvar w
  | .abs t => .abs (closeRec (k + 1) z t)
  | .app t u => .app (closeRec k z t) (closeRec k z u)
  | .pair α a b => .pair α (closeRec k z a) (closeRec k z b)
  | t => t

lemma openRec_fvar_cancel (t : LTerm) (i j x : ℕ) (u : LTerm) (hij : i ≠ j)
    (h : LTerm.openRec i u (LTerm.openRec j (.fvar x) t) = LTerm.openRec j (.fvar x) t) :
    LTerm.openRec i u t = t := by
  induction t generalizing i j <;> grind

lemma openRec_lc {t : LTerm} (ht : t.lc) (u : LTerm) : ∀ k : ℕ, LTerm.openRec k u t = t := by
  induction ht with
  | fvar _ => intro _; rfl
  | D | F | S => intro _; rfl
  | app _ _ ih1 ih2 => intro k; simp [LTerm.openRec, ih1 k, ih2 k]
  | pair α _ _ ih1 ih2 => intro k; simp [LTerm.openRec, ih1 k, ih2 k]
  | abs L b _ ih =>
    intro k
    simp only [LTerm.openRec, LTerm.abs.injEq]
    obtain ⟨x, hx⟩ := exists_notMem_finset L
    exact openRec_fvar_cancel b (k + 1) 0 x u (by omega) (ih x hx (k + 1))

lemma openRec_closeRec_aux (z y : ℕ) : ∀ (t : LTerm) (k : ℕ),
    (∀ u, LTerm.openRec k u t = t) →
    LTerm.openRec k (.fvar y) (closeRec k z t) = rn z y t
  | .bvar i, k, h => by
    have := h (.fvar 0)
    by_cases hik : i = k
    · simp [LTerm.openRec, hik] at this
    · simp [closeRec, LTerm.openRec, hik, rn]
  | .fvar w, k, _ => by by_cases hw : w = z <;> simp [closeRec, LTerm.openRec, rn, hw]
  | .abs t, k, h => by
    simp only [closeRec, LTerm.openRec, rn, LTerm.abs.injEq]
    exact openRec_closeRec_aux z y t (k + 1) (fun u => by
      have := h u; simp only [LTerm.openRec, LTerm.abs.injEq] at this; exact this)
  | .app t u, k, h => by
    simp only [closeRec, LTerm.openRec, rn, LTerm.app.injEq]
    exact ⟨openRec_closeRec_aux z y t k (fun v => by
              have := h v; simp only [LTerm.openRec, LTerm.app.injEq] at this; exact this.1),
           openRec_closeRec_aux z y u k (fun v => by
              have := h v; simp only [LTerm.openRec, LTerm.app.injEq] at this; exact this.2)⟩
  | .pair α a b, k, h => by
    simp only [closeRec, LTerm.openRec, rn, LTerm.pair.injEq, true_and]
    exact ⟨openRec_closeRec_aux z y a k (fun v => by
              have := h v; simp only [LTerm.openRec, LTerm.pair.injEq] at this; exact this.2.1),
           openRec_closeRec_aux z y b k (fun v => by
              have := h v; simp only [LTerm.openRec, LTerm.pair.injEq] at this; exact this.2.2)⟩
  | .D, _, _ | .F, _, _ | .S, _, _ => rfl

/-- Opening the closure of `z` at `y` renames `z` to `y`. -/
lemma openRec_closeRec (z y : ℕ) {t : LTerm} (ht : t.lc) :
    openTerm (closeRec 0 z t) (.fvar y) = rn z y t :=
  openRec_closeRec_aux z y t 0 (fun u => openRec_lc ht u 0)

lemma rn_self (z : ℕ) (t : LTerm) : rn z z t = t := by
  induction t <;> grind

/-! ## Local closure along `NormStepAt` steps -/

lemma normRule_lc {β : Lab} {t t' : LTerm} (h : NormRule β t t') (ht : t.lc) : t'.lc := by
  rcases h with (h | h | h) | h
  · cases h with
    | mk i _ =>
      obtain ⟨h0, h1⟩ := lc_pair_inv ht
      cases i
      · exact h0
      · exact h1
  · cases h
    obtain ⟨hf, hr⟩ := lc_app_inv ht
    obtain ⟨h0, h1⟩ := lc_pair_inv hf
    exact .pair _ (.app h0 hr) (.app h1 hr)
  · cases h
    obtain ⟨L, hL⟩ := lc_abs_inv ht
    refine .pair _ (.abs L _ (fun x hx => (lc_pair_inv (hL x hx)).1))
      (.abs L _ (fun x hx => (lc_pair_inv (hL x hx)).2))
  · cases h with
    | mk _ hn _ => exact hn

lemma cStep_lc {r : Lab → LTerm → LTerm → Prop}
    (hr : ∀ β t t', r β t t' → t.lc → t'.lc) :
    ∀ {β : Lab} {t t' : LTerm}, CStep r β t t' → t.lc → t'.lc := by
  intro β t t' h
  induction h with
  | root _ h => exact hr _ _ _ h
  | abs L t t' _ ih =>
    intro ht
    obtain ⟨L₀, hL₀⟩ := lc_abs_inv ht
    refine .abs (L ∪ L₀) _ (fun x hx => ?_)
    simp only [Finset.mem_union, not_or] at hx
    exact ih x hx.1 (hL₀ x hx.2)
  | appL _ ih => intro ht; obtain ⟨h1, h2⟩ := lc_app_inv ht; exact .app (ih h1) h2
  | appR _ ih => intro ht; obtain ⟨h1, h2⟩ := lc_app_inv ht; exact .app h1 (ih h2)
  | pairL _ ih => intro ht; obtain ⟨h1, h2⟩ := lc_pair_inv ht; exact .pair _ (ih h1) h2
  | pairR _ ih => intro ht; obtain ⟨h1, h2⟩ := lc_pair_inv ht; exact .pair _ h1 (ih h2)

lemma normStep_lc {β : Lab} {t t' : LTerm} (h : NormStepAt β t t') (ht : t.lc) : t'.lc :=
  cStep_lc (fun _ _ _ h => normRule_lc h) h ht

/-- A step under `λ` from one fresh variable, for a rule invariant under renaming. -/
lemma cStep_abs_close {r : Lab → LTerm → LTerm → Prop}
    (hr : ∀ z y β t t', r β t t' → r β (rn z y t) (rn z y t'))
    {ℓ : Lab} {z : ℕ} {s w : LTerm} (hz : z ∉ LTerm.fv s) (hw : w.lc)
    (h : CStep r ℓ (openTerm s (.fvar z)) w) : CStep r ℓ (.abs s) (.abs (closeRec 0 z w)) := by
  refine .abs ∅ _ _ (fun y _ => ?_)
  rw [openRec_closeRec z y hw, ← rn_openTerm_fresh hz]
  exact CStep.rn z y (hr z y) h

end LabRename

end SPEta
