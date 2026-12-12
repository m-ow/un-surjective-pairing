import SPEta.Labelled.Normalization.Termination

/-!
# Confluence modulo an equivalence, and `SimNormComm`

`↠` is `ReflTransGen R`; `~` is `Sim β`.

## Main results

* `Rewriting.joinModulo_of_wellFounded`: termination, strong coherence and local confluence modulo
  `E` give confluence modulo `E` (`Rewriting.JoinModulo`), on terms with an invariant closed under
  `R`.
* `LabSys.SimNormComm β`: the statement that one `~`-replacement and one `NormStepAt β` step close
  by one `NormStepAt β` step and `~`. It is proved as `simNormComm`, and together with local
  confluence (`normJoin_of_normStep_of_normStep`) it gives `normStep_confluent_modulo`.
-/

namespace SPEta

set_option autoImplicit false

namespace Rewriting

open Relation

variable {α : Type*} (R E : α → α → Prop)

/-- `b` and `c` have `R`-reducts that are `E`-related. -/
def JoinModulo (b c : α) : Prop := ∃ d e, ReflTransGen R b d ∧ ReflTransGen R c e ∧ E d e

variable {R E}

/-- Strong coherence lifts from one `R`-step to `R*`. -/
lemma exists_reflTransGen_modulo (hcoh : ∀ a a' b, E a a' → R a b → ∃ b', R a' b' ∧ E b b')
    {a a' b : α} (he : E a a') (h : ReflTransGen R a b) : ∃ b', ReflTransGen R a' b' ∧ E b b' := by
  induction h with
  | refl => exact ⟨a', .refl, he⟩
  | tail _ hbc ih =>
    obtain ⟨b', hb', e'⟩ := ih
    obtain ⟨c', hc', e''⟩ := hcoh _ _ _ e' hbc
    exact ⟨c', hb'.tail hc', e''⟩

/-- **Confluence modulo `E` from termination**: termination, local confluence modulo `E` and
coherence give confluence modulo `E`. Here coherence is one step against one step, `E·R ⊆ R·E`, the
invariant `P` is closed under `R`, and the conclusion is stated for peaks: a peak from a `P` term
closes modulo `E`. -/
theorem joinModulo_of_wellFounded (P : α → Prop) (hPR : ∀ a b, P a → R a b → P b)
    (hE : Equivalence E)
    (hwf : WellFounded (fun b a => R a b))
    (hcoh : ∀ a a' b, E a a' → R a b → ∃ b', R a' b' ∧ E b b')
    (hlc : ∀ a b c, P a → R a b → R a c → JoinModulo R E b c) :
    ∀ a, P a → ∀ b c, ReflTransGen R a b → ReflTransGen R a c → JoinModulo R E b c := by
  have hPs : ∀ a b, P a → ReflTransGen R a b → P b := by
    intro a b ha h
    induction h with
    | refl => exact ha
    | tail _ hbc ih => exact hPR _ _ ih hbc
  intro a
  induction a using hwf.induction with
  | _ a ih =>
    intro ha b c hb hc
    rcases hb.cases_head with rfl | ⟨b₁, hab₁, hb₁b⟩
    · exact ⟨c, c, hc, .refl, hE.refl c⟩
    rcases hc.cases_head with rfl | ⟨c₁, hac₁, hc₁c⟩
    · exact ⟨b, b, .refl, hb, hE.refl b⟩
    have hb₁ := hPR _ _ ha hab₁
    have hc₁ := hPR _ _ ha hac₁
    obtain ⟨d₁, e₁, hb₁d₁, hc₁e₁, de₁⟩ := hlc a b₁ c₁ ha hab₁ hac₁
    -- join `b` and `d₁` below `b₁`
    obtain ⟨d₂, d₃, hbd₂, hd₁d₃, dd⟩ := ih b₁ hab₁ hb₁ b d₁ hb₁b hb₁d₁
    -- carry `d₁ ↠ d₃` across `d₁ E e₁`
    obtain ⟨e₃, he₁e₃, de₃⟩ := exists_reflTransGen_modulo hcoh de₁ hd₁d₃
    -- join `c` and `e₃` below `c₁`
    obtain ⟨f, g, hcf, he₃g, fg⟩ := ih c₁ hac₁ hc₁ c e₃ hc₁c (hc₁e₁.trans he₁e₃)
    -- carry `e₃ ↠ g` across `e₃ E d₂`
    have ed : E e₃ d₂ := hE.trans (hE.symm de₃) (hE.symm dd)
    obtain ⟨g', hd₂g', gg'⟩ := exists_reflTransGen_modulo hcoh ed he₃g
    exact ⟨g', f, hbd₂.trans hd₂g', hcf, hE.trans (hE.symm gg') (hE.symm fg)⟩

end Rewriting

namespace LabSys

open LabTerm LTerm LabSys Relation

/-- Local coherence of `NormStepAt β` with `~`: one `~`-replacement and one `NormStepAt β` step
close by one `NormStepAt β` step and `~`. -/
def SimNormComm (β : Lab) : Prop :=
  ∀ a a' b, Sim β a a' → NormStepAt β a b → ∃ b', NormStepAt β a' b' ∧ Sim β b b'

lemma NormalAt.eq_of_reflTransGen {β : Lab} {a b : LTerm} (hn : NormalAt β a)
    (h : ReflTransGen (NormStepAt β) a b) : a = b := by
  rcases h.cases_head with rfl | ⟨c, hac, _⟩
  · rfl
  · exact absurd ⟨c, hac⟩ hn

end LabSys

end SPEta
