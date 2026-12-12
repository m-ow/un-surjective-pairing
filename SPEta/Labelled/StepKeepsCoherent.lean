import SPEta.Labelled.Rename
import SPEta.Labelled.Normalization.KeepsCoherent

/-!
# `RedRule` steps and `DupStep` steps keep `Coherent`

The invariant is `Coherent`: every pair coherent, everywhere. `ψ` is `erase`.

## Main results

* `coherent_lsubst`: substitution keeps coherence (conversion is closed under substitution);
* `coherent_rroot`: every `RedRule` rule (`β`, `π_i`, `l`, `r`) keeps coherence at its redex;
* `coherent_cStep`: a rule that keeps coherence at its redex and changes `ψ` only by conversion
  keeps it at any position (an enclosing pair stays coherent);
* `coherent_rStep`, `coherent_dupStep`: `RedRule` steps and `DupStep` steps in context keep
  `Coherent`.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace LabSys

open LabTerm LTerm LabSys

/-! ## Substitution -/

/-- Substitution of a term for a free variable. -/
def lsubst (x : ℕ) (u : LTerm) : LTerm → LTerm
  | .bvar i => .bvar i
  | .fvar y => if y = x then u else .fvar y
  | .abs t => .abs (lsubst x u t)
  | .app t v => .app (lsubst x u t) (lsubst x u v)
  | .D => .D
  | .F => .F
  | .S => .S
  | .pair α a b => .pair α (lsubst x u a) (lsubst x u b)

lemma erase_lsubst (x : ℕ) (u : LTerm) : ∀ t : LTerm,
    erase (lsubst x u t) = substVar x (erase u) (erase t)
  | .bvar _ => rfl
  | .fvar y => by by_cases h : y = x <;> simp [lsubst, erase, substVar, h]
  | .abs t => by simp [lsubst, erase, substVar, erase_lsubst x u t]
  | .app t v => by simp [lsubst, erase, substVar, erase_lsubst x u t, erase_lsubst x u v]
  | .D | .F | .S => rfl
  | .pair _ a _ => by simp [lsubst, erase, erase_lsubst x u a]

attribute [local grind =] LTerm.openRec LTerm.fv lsubst LabRename.closeRec

lemma lsubst_openRec {x y : ℕ} (hxy : y ≠ x) {u : LTerm} (hu : u.lc) (t : LTerm) (k : ℕ) :
    lsubst x u (LTerm.openRec k (.fvar y) t) = LTerm.openRec k (.fvar y) (lsubst x u t) := by
  induction t generalizing k <;> grind [LabRename.openRec_lc]

lemma lsubst_openTerm_fresh {x : ℕ} (u : LTerm) (t : LTerm) (k : ℕ) (h : x ∉ LTerm.fv t) :
    lsubst x u (LTerm.openRec k (.fvar x) t) = LTerm.openRec k u t := by
  induction t generalizing k <;> grind

/-- Substitution keeps coherence. -/
theorem coherent_lsubst (x : ℕ) {u : LTerm} (hu : Coherent u) {t : LTerm} (ht : Coherent t) :
    Coherent (lsubst x u t) := by
  induction ht with
  | fvar y =>
    by_cases h : y = x
    · simp [lsubst, h]; exact hu
    · simp [lsubst, h]; exact .fvar y
  | D => exact .D
  | F => exact .F
  | S => exact .S
  | abs L t _ ih =>
    refine .abs (L ∪ {x}) _ (fun y hy => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    have := ih y hy.1
    unfold LTerm.openTerm at this ⊢
    rwa [lsubst_openRec hy.2 hu.lc] at this
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | pair hc _ _ ih1 ih2 =>
    refine .pair ?_ ih1 ih2
    rw [erase_lsubst, erase_lsubst]
    exact LRSystem.Conv.substVar_of_lc x (erase_lc hu.lc) hc

/-- `β` keeps coherence: `t^u = (t^x)[x := u]` for `x` fresh. -/
theorem coherent_openTerm {t u : LTerm} (ht : Coherent (.abs t)) (hu : Coherent u) :
    Coherent (openTerm t u) := by
  obtain ⟨L, hL⟩ := ht.abs_inv
  obtain ⟨x, hx⟩ := exists_notMem_finset (L ∪ LTerm.fv t)
  simp only [Finset.mem_union, not_or] at hx
  have := coherent_lsubst x hu (hL x hx.1)
  unfold LTerm.openTerm at this ⊢
  rwa [lsubst_openTerm_fresh u t 0 hx.2] at this

/-! ## `RedRule` at the redex -/

theorem coherent_rroot {β : Lab} {t t' : LTerm} (h : RedRule β t t')
    (ht : Coherent t) : Coherent t' := by
  rcases h with h | h | h | h
  · cases h with
    | mk _ _ =>
      obtain ⟨h1, h2⟩ := Coherent.app_inv ht
      exact coherent_openTerm h1 h2
  · cases h with
    | fst _ _ => exact (Coherent.app_inv (Coherent.app_inv (Coherent.app_inv ht).2).1).2
    | snd _ _ => exact (Coherent.app_inv (Coherent.app_inv ht).2).2
  · cases h with
    | mk _ _ _ _ => exact (Coherent.app_inv (Coherent.app_inv (Coherent.app_inv ht).1).2).2
  · cases h with
    | mk _ _ _ _ => exact (Coherent.app_inv (Coherent.app_inv ht).2).2

/-! ## In context -/

/-- A rule that keeps coherence at its redex, and whose steps change `ψ` only by conversion, keeps
coherence at any position. -/
theorem coherent_cStep {r : Lab → LTerm → LTerm → Prop}
    (hr : ∀ β t t', r β t t' → Coherent t → Coherent t')
    (hc : ∀ β t t', CStep r β t t' → Coherent t → Conv (erase t) (erase t')) :
    ∀ {β : Lab} {t t' : LTerm}, CStep r β t t' → Coherent t → Coherent t' := by
  intro β t t' h
  induction h with
  | root _ h => exact hr _ _ _ h
  | abs L t t' _ ih =>
    intro ht
    obtain ⟨L', hL'⟩ := ht.abs_inv
    refine .abs (L ∪ L') _ (fun x hx => ?_)
    simp only [Finset.mem_union, not_or] at hx
    exact ih x hx.1 (hL' x hx.2)
  | appL _ ih =>
    intro ht; obtain ⟨h1, h2⟩ := Coherent.app_inv ht; exact .app (ih h1) h2
  | appR _ ih =>
    intro ht; obtain ⟨h1, h2⟩ := Coherent.app_inv ht; exact .app h1 (ih h2)
  | pairL h₀ ih =>
    intro ht
    obtain ⟨hab, h1, h2⟩ := ht.pair_inv
    exact .pair ((hc _ _ _ h₀ h1).symm.trans hab) (ih h1) h2
  | pairR h₀ ih =>
    intro ht
    obtain ⟨hab, h1, h2⟩ := ht.pair_inv
    exact .pair (hab.trans (hc _ _ _ h₀ h2)) h1 (ih h2)

theorem conv_rStep {β : Lab} {t t' : LTerm} (h : CStep RedRule β t t') (ht : Coherent t) :
    Conv (erase t) (erase t') := by
  rcases reflGen_cases (erase_rStep h ht.lc) with e | h'
  · rw [e]; exact .refl _
  · exact LRSystem.redLR_conv h'

theorem coherent_rStep {β : Lab} {t t' : LTerm} (h : CStep RedRule β t t')
    (ht : Coherent t) : Coherent t' :=
  coherent_cStep (fun _ _ _ h ht => coherent_rroot h ht) (fun _ _ _ h ht => conv_rStep h ht) h ht

theorem coherent_dupStep {β : Lab} {t t' : LTerm} (h : CStep DupStep β t t')
    (ht : Coherent t) : Coherent t' :=
  coherent_cStep (fun _ _ _ h ht => by cases h; exact .pair (.refl _) ht ht)
    (fun _ _ _ h _ => by rw [erase_cStep (fun _ _ _ h => h.erase_eq) h]; exact .refl _) h ht

end LabSys

end SPEta
