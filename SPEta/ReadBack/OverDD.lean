import SPEta.ReadBack.FrozenStart
import SPEta.Confluence.ParPlus.ChurchRosser

/-!
# Reading back along `DupDev`: `UN` from joinability of starts

Notation: `ψ` is `erase`, `x ∼ y` is `Sim .nil x y`, `≈′` is `LRSystem.ApproxS`.

Fix `UNUpTo n` and a normal form `p` with `sz p ≤ n + 1`. Every `DupDev`-reduct of `start p` is
`∼` to a term frozen at `p` (`reflTransGen_simFrozen`):

* `splitDev_simP_of_admissible`: a `SplitDev true` derivation from an admissible term has tag
  `.tm` and is a `SimP` step. Its base rules are `RedRule` redexes (`not_admissible_of_rStep`);
  a split rule passes admissibility to its first premise (`ψ [P₀,P₁] = ψ P₀`, and `Rigid`), whose
  tag is then `.tm`;
* hence a `DevNorm` step from a frozen term ends `∼` to the `NormalFormAt` of its source
  (`LabSys.nf_sim`);
* `frozen_dupNormSteps`: `ReflTransGen (DupNormAt .nil)` keeps `Frozen p` (`dupStep_rigid`,
  `normStep_rigid`), and it moves along `∼` (`dupNormSteps_sim`);
* `dupDev_simFrozen`: `ParPlus.dupDev_of_sim` moves a `DupDev` step to the frozen term.

So a valley `start p ↠ c ∼ d ↞ start q` (`↠` is `ReflTransGen DupDev`) between normal forms gives
`p ≈′ q` (`erase_sim`), hence `p = q` (`LRSystem.approxS_nf_eq`): `UNUpTo (n + 1)`
(`unUpTo_succ`), and `UN` from `StartsJoinable` alone (`un_of_startsJoinable`).

The induction `UNUpTo n ⇒ UNUpTo (n + 1)` on the size of terms is needed because both
`LRSystem.not_redLR_of_nf` (a normal form has no `RedLR` step) and `LRSystem.approxS_nf_eq` use UN
on smaller terms: their side conditions compare non-subterms such as `S x` and `y`.
-/

namespace SPEta

open PreTerm (sz)

set_option autoImplicit false

namespace ReadBack

open LabTerm LTerm LabSys LRSystem Relation RProjection Confluence ParPlus RProjectionPlus

/-- Joinability of starts: if `M` is locally closed and convertible to `N`, then `start M` and
`start N` have `DupDev`-reducts `c` and `d` with `c ∼ d`. -/
def StartsJoinable : Prop :=
  ∀ M N : PreTerm, PreTerm.lc M → Conv M N →
    ∃ c d, ReflTransGen DupDev (start M) c ∧ ReflTransGen DupDev (start N) d ∧ c ∼ d

lemma good_start {M : PreTerm} (hM : PreTerm.lc M) : Good (start M) :=
  ⟨coherent_of_reflTransGen (normalFormAt_start M).1 (LabSys.coherent_embed hM),
    (normalFormAt_start M).2,
    RProjection.wf_reflTransGen_normStep (normalFormAt_start M).1 (RProjection.wf_embed M _)⟩

/-- `x` is `∼` to a term frozen at `p`. -/
def SimFrozen (p : PreTerm) (x : LTerm) : Prop := ∃ y, Frozen p y ∧ x ∼ y

variable {n : ℕ} (ih : UNUpTo n)
include ih

/-- **A `SplitDev true` derivation from an admissible term** has tag `.tm` and is a `SimP` step.
The hypothesis `Admissible n t` sits after the colon for the induction. -/
theorem splitDev_simP_of_admissible {m : Tag} {β : Lab} {t d : LTerm} (h : SplitDev true m β t d) :
    Admissible n t → m = .tm ∧ SimP β t d := by
  induction h with
  | tpos h1 h2 h3 => exact fun _ => ⟨rfl, .tpos h1 h2 h3⟩
  | fvar x hβ => exact fun _ => ⟨rfl, .fvar x hβ⟩
  | D hβ => exact fun _ => ⟨rfl, .D hβ⟩
  | F hβ => exact fun _ => ⟨rfl, .F hβ⟩
  | S hβ => exact fun _ => ⟨rfl, .S hβ⟩
  | abs L t t' hβ _ ihs =>
    intro hp
    obtain ⟨L', hL'⟩ := admissible_abs hp
    refine ⟨rfl, .abs (L ∪ L') t t' hβ (fun x hx => ?_)⟩
    simp only [Finset.mem_union, not_or] at hx
    exact (ihs x hx.1 (hL' x hx.2)).2
  | app hβ _ _ ih1 ih2 =>
    intro hp
    exact ⟨rfl, .app hβ (ih1 (admissible_app hp).1).2 (ih2 (admissible_app hp).2).2⟩
  | pair hβ c1 c2 _ _ ih1 ih2 =>
    intro hp
    exact ⟨rfl, .pair hβ c1 c2 (ih1 (admissible_pair hp).1).2 (ih2 (admissible_pair hp).2).2⟩
  | beta L hβ _ _ _ _ =>
    intro hp
    obtain ⟨c1, c2⟩ := Coherent.app_inv hp.1
    exact (not_admissible_of_rStep ih (.root hβ (.inl (.mk c1.lc c2.lc))) hp).elim
  | dev hm _ ihs => exact fun hp => absurd (ihs hp).1 hm
  | fbase hβ _ cu _ =>
    intro hp
    obtain ⟨-, c⟩ := Coherent.app_inv hp.1
    obtain ⟨c', -⟩ := Coherent.app_inv c
    obtain ⟨-, ct⟩ := Coherent.app_inv c'
    exact (not_admissible_of_rStep ih (.root hβ (.inr (.inl (.fst ct.lc cu.lc)))) hp).elim
  | sbase hβ ct _ _ =>
    intro hp
    obtain ⟨-, c⟩ := Coherent.app_inv hp.1
    obtain ⟨-, cu⟩ := Coherent.app_inv c
    exact (not_admissible_of_rStep ih (.root hβ (.inr (.inl (.snd ct.lc cu.lc)))) hp).elim
  | lbase hβ hh cy hc _ _ =>
    intro hp
    obtain ⟨c, -⟩ := Coherent.app_inv hp.1
    obtain ⟨-, c⟩ := Coherent.app_inv c
    obtain ⟨-, cx⟩ := Coherent.app_inv c
    exact (not_admissible_of_rStep ih
        (.root hβ (.inr (.inr (.inl (.mk hh cx.lc cy.lc hc))))) hp).elim
  | rbase hβ hh cy hc _ _ =>
    intro hp
    obtain ⟨-, c⟩ := Coherent.app_inv hp.1
    obtain ⟨-, cx⟩ := Coherent.app_inv c
    exact (not_admissible_of_rStep ih
        (.root hβ (.inr (.inr (.inr (.mk hh cx.lc cy.lc hc))))) hp).elim
  | fsplit _ _ _ _ _ ih0 _ | ssplit _ _ _ _ _ ih0 _ =>
    rintro ⟨c, r, hn, hs⟩
    obtain ⟨cf, cp⟩ := Coherent.app_inv c
    obtain ⟨-, c0, -⟩ := cp.pair_inv
    exact absurd (ih0 ⟨.app cf c0, ⟨trivial, r.2.2.1⟩, hn, hs⟩).1 (by decide)
  | lsplit _ _ _ _ _ _ ih0 _ =>
    rintro ⟨c, r, hn, hs⟩
    obtain ⟨c, cy⟩ := Coherent.app_inv c
    obtain ⟨-, cp⟩ := Coherent.app_inv c
    obtain ⟨-, c0, -⟩ := cp.pair_inv
    exact absurd (ih0 ⟨.app (.app .D c0) cy, ⟨⟨trivial, r.1.2.2.1⟩, r.2⟩, hn, hs⟩).1 (by decide)
  | rsplit _ _ _ _ _ _ ih0 _ =>
    rintro ⟨c, r, hn, hs⟩
    obtain ⟨cl, cp⟩ := Coherent.app_inv c
    obtain ⟨-, c0, -⟩ := cp.pair_inv
    exact absurd (ih0 ⟨.app cl c0, ⟨r.1, r.2.2.1⟩, hn, hs⟩).1 (by decide)

/-- `ReflTransGen (DupNormAt .nil)` keeps `Frozen p`. -/
lemma frozen_dupNormSteps {p : PreTerm} (hn : NF p) (hs : sz p ≤ n + 1) {a b : LTerm}
    (h : ReflTransGen (DupNormAt .nil) a b) (ha : Frozen p a) : Frozen p b := by
  induction h with
  | refl => exact ha
  | tail _ hst ihs =>
    obtain ⟨c, hc, hN⟩ := hst
    obtain ⟨ca, ra, ea⟩ := ihs
    obtain ⟨r', e'⟩ := dupStep_rigid hc ⟨ca, ra, ea ▸ hn, ea ▸ hs⟩
    exact frozen_reflTransGen_normStep ih hn hs hN.1 ⟨coherent_dupStep hc ca, r', e'.trans ea⟩

/-- **`DupDev` steps keep `SimFrozen p`** from a `Good` term. -/
theorem dupDev_simFrozen {p : PreTerm} (hn : NF p) (hs : sz p ≤ n + 1) {x b : LTerm} (gx : Good x)
    (hx : SimFrozen p x) (h : DupDev x b) : SimFrozen p b := by
  obtain ⟨y, iy, sxy⟩ := hx
  obtain ⟨y₁, y₂, p1, ⟨d, hpd, hdN⟩, z, q, s⟩ := dupDev_of_sim gx sxy h
  have iy₁ := frozen_dupNormSteps ih hn hs p1 iy
  have sd := (splitDev_simP_of_admissible ih hpd ⟨iy₁.1, iy₁.2.1, iy₁.2.2 ▸ hn, iy₁.2.2 ▸ hs⟩).2
  obtain ⟨y₁N, hy₁N⟩ := exists_normalFormAt .nil y₁
  have iy₁N := frozen_reflTransGen_normStep ih hn hs hy₁N.1 iy₁
  have e : y₁N ∼ y₂ := LabSys.nf_sim iy₁.1 (.inr sd) hy₁N hdN
  have cy₂ : Coherent y₂ := coherent_of_reflTransGen hdN.1 (SplitDev.cc hpd).2.1
  obtain ⟨z', q', ez⟩ := dupNormSteps_sim cy₂ (sim_nil_equivalence.symm e) q
  exact ⟨z', frozen_dupNormSteps ih hn hs q' iy₁N, sim_nil_equivalence.trans
      (sim_nil_equivalence.symm s) ez⟩

/-- **Reducts of the start of a normal form are frozen up to `∼`.** Assuming `UNUpTo n`, if `p`
is normal with `sz p ≤ n + 1` and `start p` reaches `N` by `ReflTransGen DupDev`, then `N ∼ y`
with `y` frozen at `p`. -/
theorem reflTransGen_simFrozen {p : PreTerm} (hp : PreTerm.lc p) (hn : NF p) (hs : sz p ≤ n + 1)
    {N : LTerm} (h : ReflTransGen DupDev (start p) N) : SimFrozen p N := by
  induction h with
  | refl => exact ⟨_, start_frozen ih hp hn hs, .inl rfl⟩
  | tail hab hbc ihs => exact dupDev_simFrozen ih hn hs (good_dupDevs (good_start hp) hab) ihs hbc

/-- **`UNUpTo (n + 1)` from `UNUpTo n`** and `StartsJoinable`, by `reflTransGen_simFrozen` on
both sides. -/
theorem unUpTo_succ (J : StartsJoinable) : UNUpTo (n + 1) := by
  intro p q hsp hsq hp hq hnp hnq hc
  obtain ⟨c, d, hc', hd', s⟩ := J p q hp hc
  obtain ⟨yc, ⟨-, -, ec⟩, sc⟩ := reflTransGen_simFrozen ih hp hnp hsp hc'
  obtain ⟨yd, ⟨-, -, ed⟩, sd⟩ := reflTransGen_simFrozen ih hq hnq hsq hd'
  have a := erase_sim nil_ne_T
      (sim_nil_equivalence.trans (sim_nil_equivalence.symm sc) (sim_nil_equivalence.trans s sd))
  rw [ec, ed] at a
  exact approxS_nf_eq ih hsp hsq hp hq hnp hnq a

omit ih in
/-- `UNUpTo n` for every `n`, by induction from `unUpTo_succ`. -/
lemma unUpTo_all (J : StartsJoinable) : ∀ n, UNUpTo n
  | 0 => fun p _ hs => by have := sz_pos p; omega
  | n + 1 => unUpTo_succ (unUpTo_all J n) J

omit ih in
/-- **UN for λβηSP from joinability of starts**: if the starts of convertible terms have
`∼`-related `DupDev`-reducts, then two convertible normal forms are equal. -/
theorem un_of_startsJoinable (J : StartsJoinable) : UN := by
  intro p q hnp hnq hc
  rcases hc.eq_or_lc with e | hs
  · exact e
  · exact unUpTo_all J (max (sz p) (sz q)) p q (le_max_left _ _) (le_max_right _ _)
      hs.1 hs.2 hnp hnq hc

end ReadBack

end SPEta
