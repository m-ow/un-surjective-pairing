import SPEta.Labelled.StepRespectsSim

/-!
# Parallel `RedRule` reduction on labelled terms

`Par β a c`: `c` comes from `a` by contracting, in parallel, any set of `RedRule` redexes (`β`,
`π_i`, `l`, `r`) at defined positions, including redexes nested inside others. A derivation of `Par`
is a choice of which redexes to contract.

As in `~` (`SimP`), a transient (`T`) position is inert: there `Par` relates any two coherent terms
with convertible `ψ` (`erase`). So `~ ⊆ Par`, and a redex that a contraction carries into `T`
(labels only go up, and `T` is the top) needs no further contraction.

## Main results

* `Par.refl`, `SimP.par`: `Par` is reflexive on coherent terms and contains `~`;
* `par_of_rStep`: one `RedRule` step in context is a `Par` step.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace LabSys

open LabTerm LTerm LabSys LabRename Relation

/-- Parallel `RedRule` reduction at root label `β`. -/
inductive Par : Lab → LTerm → LTerm → Prop where
  | tpos {t t' : LTerm} : Coherent t → Coherent t' → Conv (erase t) (erase t') → Par .T t t'
  | fvar {β : Lab} (x : ℕ) : β ≠ .T → Par β (.fvar x) (.fvar x)
  | D {β : Lab} : β ≠ .T → Par β .D .D
  | F {β : Lab} : β ≠ .T → Par β .F .F
  | S {β : Lab} : β ≠ .T → Par β .S .S
  | abs (L : Finset ℕ) {β : Lab} (t t' : LTerm) : β ≠ .T →
      (∀ x ∉ L, Par β (openTerm t (.fvar x)) (openTerm t' (.fvar x))) →
      Par β (.abs t) (.abs t')
  | app {β : Lab} {t t' u u' : LTerm} : β ≠ .T → Par β t t' → Par (argLab t β) u u' →
      Par β (.app t u) (.app t' u')
  | pair {β : Lab} {α : List Bool} {a a' b b' : LTerm} : β ≠ .T → Conv (erase a) (erase b) →
      Conv (erase a') (erase b') → Par (compLab α false β) a a' → Par (compLab α true β) b b' →
      Par β (.pair α a b) (.pair α a' b')
  | beta (L : Finset ℕ) {β : Lab} {t t' u u' : LTerm} : β ≠ .T →
      (∀ x ∉ L, Par β (openTerm t (.fvar x)) (openTerm t' (.fvar x))) → Par .nil u u' →
      Par β (.app (.abs t) u) (openTerm t' u')
  | fst {β : Lab} {t t' u : LTerm} : β ≠ .T → Par β t t' → Coherent u →
      Par β (.app .F (.app (.app .D t) u)) t'
  | snd {β : Lab} {t u u' : LTerm} : β ≠ .T → Coherent t → Par β u u' →
      Par β (.app .S (.app (.app .D t) u)) u'
  | lrule {β : Lab} {x x' y : LTerm} : β ≠ .T → β.head = some false → Coherent y →
      Conv (erase (.app .S x)) (erase y) → Par β x x' → Par β (.app (.app .D (.app .F x)) y) x'
  | rrule {β : Lab} {x x' y : LTerm} : β ≠ .T → β.head = some true → Coherent y →
      Conv (erase (.app .F x)) (erase y) → Par β x x' → Par β (.app (.app .D y) (.app .S x)) x'

/-! ## Coherence and `ψ` -/

lemma conv_abs {L : Finset ℕ} {t t' : LTerm}
    (h : ∀ x ∉ L, Conv (erase (openTerm t (.fvar x))) (erase (openTerm t' (.fvar x)))) :
    Conv (erase (.abs t)) (erase (.abs t')) :=
  Conv.abs_cong L (erase t) (erase t') (fun x hx => by simpa [erase_openTerm, erase] using h x hx)

/-! ## Reflexivity and `~ ⊆ Par` -/

theorem SimP.par {β : Lab} {a c : LTerm} (h : SimP β a c) : Par β a c := by
  induction h with
  | tpos h1 h2 h3 => exact .tpos h1 h2 h3
  | fvar x hβ => exact .fvar x hβ
  | D hβ => exact .D hβ
  | F hβ => exact .F hβ
  | S hβ => exact .S hβ
  | abs L t t' hβ _ ih => exact .abs L t t' hβ ih
  | app hβ _ _ ih1 ih2 => exact .app hβ ih1 ih2
  | pair hβ c1 c2 _ _ ih1 ih2 => exact .pair hβ c1 c2 ih1 ih2

theorem Par.refl {t : LTerm} (ht : Coherent t) (β : Lab) : Par β t t := SimP.par (SimP.refl ht β)

/-! ## Substitution -/

attribute [local grind =] LTerm.openRec LTerm.fv lsubst LabRename.closeRec rn

lemma lsubst_openRec_gen (x : ℕ) {w : LTerm} (hw : w.lc) (u : LTerm) (t : LTerm) (k : ℕ) :
    lsubst x w (LTerm.openRec k u t) = LTerm.openRec k (lsubst x w u) (lsubst x w t) := by
  induction t generalizing k <;> grind [LabRename.openRec_lc]

/-! ## One `RedRule` step is a `Par` step -/

theorem par_of_rroot {β : Lab} (hβ : β ≠ .T) {a c : LTerm} (h : RedRule β a c) (ha : Coherent a) :
    Par β a c := by
  rcases h with h | h | h | h
  · cases h with
    | mk _ _ =>
      obtain ⟨hf, hu⟩ := Coherent.app_inv ha
      obtain ⟨L, hL⟩ := hf.abs_inv
      exact .beta L hβ (fun x hx => Par.refl (hL x hx) β) (Par.refl hu _)
  · cases h with
    | fst _ _ =>
      obtain ⟨-, h1⟩ := Coherent.app_inv ha
      obtain ⟨h2, hu⟩ := Coherent.app_inv h1
      exact .fst hβ (Par.refl (Coherent.app_inv h2).2 β) hu
    | snd _ _ =>
      obtain ⟨-, h1⟩ := Coherent.app_inv ha
      obtain ⟨h2, hu⟩ := Coherent.app_inv h1
      exact .snd hβ (Coherent.app_inv h2).2 (Par.refl hu β)
  · cases h with
    | mk hh _ _ hc =>
      obtain ⟨h1, hy⟩ := Coherent.app_inv ha
      exact .lrule hβ hh hy hc (Par.refl (Coherent.app_inv (Coherent.app_inv h1).2).2 β)
  · cases h with
    | mk hh _ _ hc =>
      obtain ⟨h1, h2⟩ := Coherent.app_inv ha
      exact .rrule hβ hh (Coherent.app_inv h1).2 hc (Par.refl (Coherent.app_inv h2).2 β)

/-- **One `RedRule` step in context is a `Par` step**, from a coherent term. -/
theorem par_of_rStep {β : Lab} {a c : LTerm} (h : CStep RedRule β a c) (ha : Coherent a) :
    Par β a c := by
  induction h with
  | root hβ hr => exact par_of_rroot hβ hr ha
  | abs L t t' hs ih =>
    have hβ := CStep.ne_T (CStep.abs L t t' hs)
    obtain ⟨L', hL'⟩ := ha.abs_inv
    exact .abs (L ∪ L') t t' hβ (fun x hx => by
      simp only [Finset.mem_union, not_or] at hx
      exact ih x hx.1 (hL' x hx.2))
  | appL h₀ ih =>
    obtain ⟨h1, h2⟩ := Coherent.app_inv ha
    exact .app (CStep.ne_T h₀) (ih h1) (Par.refl h2 _)
  | appR h₀ ih =>
    obtain ⟨h1, h2⟩ := Coherent.app_inv ha
    exact .app (CStep.ne_T (r := RedRule) (.appR h₀)) (Par.refl h1 _) (ih h2)
  | pairL h₀ ih =>
    obtain ⟨c, h1, h2⟩ := ha.pair_inv
    have hβ := CStep.ne_T (r := RedRule) (.pairL (b := .D) h₀)
    exact .pair hβ c ((conv_rStep h₀ h1).symm.trans c) (ih h1) (Par.refl h2 _)
  | pairR h₀ ih =>
    obtain ⟨c, h1, h2⟩ := ha.pair_inv
    have hβ := CStep.ne_T (r := RedRule) (.pairR (a := .D) h₀)
    exact .pair hβ c (c.trans (conv_rStep h₀ h2)) (Par.refl h1 _) (ih h2)

end LabSys

end SPEta
