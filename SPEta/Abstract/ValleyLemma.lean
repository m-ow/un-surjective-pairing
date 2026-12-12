import Mathlib.Logic.Relation

/-!
# A rewriting system with an invariant, and the valley lemma

`ValleyLemma.LabSys` (not the namespace `SPEta.LabSys`): a rewriting system with a relation `sim`
(an equivalence under `HypsJ`) and an invariant `good`. The instance used by `un` is
`Conversion.dupDevSys` (step `ParPlus.DupDev`); its `HypsJ` is `Conversion.hypsJ_dupDevSys`.

In this file `~` is the field `sim`, `↠` is `RT` (the reflexive-transitive closure of `step`), and
`=*` is `SysConvG`.

Fields of `LabSys`:

* `T`      the terms;
* `step`   one step of the system;
* `sim`    `~`, a relation on terms (an equivalence under `HypsJ`);
* `good`   the invariant.

The hypotheses `HypsJ`:

* `sim_equiv`  `~` is an equivalence;
* `good_step`  steps keep `good`;
* `conf`       confluence modulo `~` on `good` terms;
* `coh`        `~` is a simulation for `↠` on `good` terms.

## Main results

* `LabSys.joinable_of_sysConvG`: from `HypsJ`, two terms related by `SysConvG` (a conversion whose
  links join `good` terms) have reducts related by `~`.
-/

namespace SPEta

set_option autoImplicit false

namespace ValleyLemma

/-- The interface the labelled system has to provide. -/
structure LabSys where
  /-- labelled terms -/
  T : Type
  /-- one step -/
  step : T → T → Prop
  /-- the equivalence `~` -/
  sim : T → T → Prop
  /-- the invariant on which the system is confluent -/
  good : T → Prop

namespace LabSys

variable (S : LabSys)

/-- `↠` of the system. -/
abbrev RT : S.T → S.T → Prop := Relation.ReflTransGen S.step

/-- `=*` through invariant terms: every link joins two `good` terms. -/
def SysConvG : S.T → S.T → Prop :=
  Relation.EqvGen (fun a b => S.good a ∧ S.good b ∧ (S.step a b ∨ S.sim a b))

/-- Two terms have reducts that are `~`-equal. -/
def Joinable (a b : S.T) : Prop :=
  ∃ c d, S.RT a c ∧ S.RT b d ∧ S.sim c d

/-- The hypotheses of the valley lemma, from which `SysConvG`-related terms are `Joinable` (the `J`
of `HypsJ`). -/
structure HypsJ : Prop where
  /-- `~` is an equivalence. -/
  sim_equiv : Equivalence S.sim
  /-- the invariant is kept by steps -/
  good_step : ∀ a b, S.good a → S.step a b → S.good b
  /-- Church–Rosser of the system, modulo `~`, on invariant terms. -/
  conf : ∀ a b c, S.good a → S.RT a b → S.RT a c → S.Joinable b c
  /-- `~` simulates `↠`, on invariant terms. -/
  coh : ∀ a a' b, S.good a → S.sim a a' → S.RT a b → ∃ b', S.RT a' b' ∧ S.sim b b'

variable {S}

lemma joinable_refl (h : S.HypsJ) (a : S.T) : S.Joinable a a :=
  ⟨a, a, .refl, .refl, h.sim_equiv.refl a⟩

lemma joinable_symm (h : S.HypsJ) {a b : S.T} (hab : S.Joinable a b) : S.Joinable b a := by
  obtain ⟨c, d, hc, hd, hcd⟩ := hab
  exact ⟨d, c, hd, hc, h.sim_equiv.symm hcd⟩

lemma good_reflTransGen (h : S.HypsJ) {a b : S.T} (ha : S.good a) (hab : S.RT a b) : S.good b := by
  induction hab with
  | refl => exact ha
  | tail _ hbc ih => exact h.good_step _ _ ih hbc

/-- The transitivity step of the valley: join the middle term's two reducts by `conf`, and carry the
result across the `~` on each side by `coh`. The middle term is invariant, and so are its reducts.
-/
lemma joinable_trans (h : S.HypsJ) {a b c : S.T} (hb : S.good b) (hab : S.Joinable a b)
    (hbc : S.Joinable b c) : S.Joinable a c := by
  obtain ⟨c₁, d₁, hac₁, hbd₁, s₁⟩ := hab
  obtain ⟨c₂, d₂, hbc₂, hcd₂, s₂⟩ := hbc
  obtain ⟨e, f, hd₁e, hc₂f, sef⟩ := h.conf b d₁ c₂ hb hbd₁ hbc₂
  obtain ⟨e', hc₁e', see'⟩ := h.coh d₁ c₁ e (good_reflTransGen h hb hbd₁) (h.sim_equiv.symm s₁) hd₁e
  obtain ⟨f', hd₂f', sff'⟩ := h.coh c₂ d₂ f (good_reflTransGen h hb hbc₂) s₂ hc₂f
  refine ⟨e', f', hac₁.trans hc₁e', hcd₂.trans hd₂f', ?_⟩
  exact h.sim_equiv.trans (h.sim_equiv.symm see') (h.sim_equiv.trans sef sff')

/-- A `SysConvG` conversion is trivial, or joins two `good` terms that are `Joinable`. The proof is
by induction on the conversion, with `joinable_trans` for the transitivity case. -/
lemma eq_or_joinable_of_sysConvG (h : S.HypsJ) {a b : S.T} (hab : S.SysConvG a b) :
    a = b ∨ (S.good a ∧ S.good b ∧ S.Joinable a b) := by
  induction hab with
  | rel x y hxy =>
    obtain ⟨gx, gy, hs | hs⟩ := hxy
    · exact .inr ⟨gx, gy, y, y, .single hs, .refl, h.sim_equiv.refl y⟩
    · exact .inr ⟨gx, gy, x, y, .refl, .refl, hs⟩
  | refl x => exact .inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨gx, gy, j⟩
    · exact .inl rfl
    · exact .inr ⟨gy, gx, joinable_symm h j⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨gx, gy, j1⟩
    · exact ih2
    rcases ih2 with rfl | ⟨_, gz, j2⟩
    · exact .inr ⟨gx, gy, j1⟩
    · exact .inr ⟨gx, gz, joinable_trans h gy j1 j2⟩

/-- **The valley**: under `HypsJ`, two terms related by `SysConvG` are `Joinable`, i.e. they have
reducts related by `~`. -/
lemma joinable_of_sysConvG (h : S.HypsJ) {a b : S.T} (hab : S.SysConvG a b) : S.Joinable a b := by
  rcases eq_or_joinable_of_sysConvG h hab with rfl | ⟨_, _, j⟩
  · exact joinable_refl h a
  · exact j

end LabSys

end ValleyLemma

end SPEta
