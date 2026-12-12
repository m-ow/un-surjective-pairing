import SPEta.Confluence.ParPlus.DDiamond

/-!
# Church–Rosser of `DupDev` up to `Sim .nil`

`DupDev` is `ReflTransGen (DupNormAt .nil)`, then `DevNorm`, then `DupReach`. From the diamond
`dupDev_diamond_sim` and `dupDev_of_sim` (`Sim .nil` commutes with `DupDev`, with the same
target), by the strip lemma `dupDev_strip`: `dupDev_church_rosser`, Church–Rosser of `DupDev` up
to `Sim .nil` on `Good` terms. `dupDevs_sim`: `Sim .nil` lifts along `ReflTransGen DupDev`.
-/

namespace SPEta

set_option autoImplicit false

namespace ParPlus

open LabTerm LTerm LabSys Relation RProjection Confluence

/-- A `DupDev` step from a `Good` term `a` is also a `DupDev` step, to the same target, from any
`a'` with `Sim .nil a a'`. -/
theorem dupDev_of_sim {a a' b : LTerm} (ha : Good a) (e : Sim .nil a a')
    (h : DupDev a b) : DupDev a' b := by
  obtain ⟨a₁, a₂, p1, o, c, q, s⟩ := h
  obtain ⟨a₁', p1', e1⟩ := dupNormSteps_sim ha.1 e p1
  obtain ⟨a₂', o', e2⟩ := devNorm_sim e1 o
  have g₂ := good_devNorm (good_dupNormSteps ha p1) o
  obtain ⟨c', q', e3⟩ := dupNormSteps_sim g₂.1 e2 q
  exact ⟨a₁', a₂', p1', o', c', q', sim_nil_equivalence.trans (sim_nil_equivalence.symm e3) s⟩

lemma good_dupDevs {a b : LTerm} (ha : Good a) (h : ReflTransGen DupDev a b) : Good b := by
  induction h with
  | refl => exact ha
  | tail _ s ih => exact good_dupDev ih s

/-- The strip lemma for `DupDev`, up to `Sim .nil`. -/
lemma dupDev_strip {a b c : LTerm} (ha : Good a) (hab : DupDev a b)
    (hac : ReflTransGen DupDev a c) :
    ∃ z z', ReflTransGen DupDev b z ∧ DupDev c z' ∧ Sim .nil z z' := by
  induction hac with
  | refl => exact ⟨b, b, .refl, hab, .inl rfl⟩
  | @tail c₁ c₂ hac₁ hc ih =>
    obtain ⟨z, z', bz, c₁z', e⟩ := ih
    have gc₁ := good_dupDevs ha hac₁
    obtain ⟨w, w', c₂w, z'w', ew⟩ := dupDev_diamond_sim gc₁ hc c₁z'
    exact ⟨w', w, bz.tail (dupDev_of_sim (good_dupDev gc₁ c₁z') (sim_nil_equivalence.symm e) z'w'),
        c₂w, sim_nil_equivalence.symm ew⟩

/-- **Church–Rosser of `DupDev` up to `Sim .nil`** on `Good` terms. -/
theorem dupDev_church_rosser {a b c : LTerm} (ha : Good a) (hab : ReflTransGen DupDev a b)
    (hac : ReflTransGen DupDev a c) :
    ∃ z z', ReflTransGen DupDev b z ∧ ReflTransGen DupDev c z' ∧ Sim .nil z z' := by
  induction hab with
  | refl => exact ⟨c, c, hac, .refl, .inl rfl⟩
  | @tail b₁ b₂ hab₁ hb ih =>
    obtain ⟨z, z', b₁z, cz', e⟩ := ih
    have gb₁ := good_dupDevs ha hab₁
    obtain ⟨y, y', b₂y, zy', ey⟩ := dupDev_strip gb₁ hb b₁z
    exact ⟨y, y', b₂y, cz'.tail (dupDev_of_sim (good_dupDevs gb₁ b₁z) e zy'), ey⟩

/-- `Sim .nil` lifts along `ReflTransGen DupDev`: if `Good a`, `Sim .nil a a'` and
`ReflTransGen DupDev a b`, then `ReflTransGen DupDev a' b'` with `Sim .nil b b'`. -/
theorem dupDevs_sim {a a' b : LTerm} (ha : Good a) (e : Sim .nil a a')
    (h : ReflTransGen DupDev a b) :
    ∃ b', ReflTransGen DupDev a' b' ∧ Sim .nil b b' := by
  induction h with
  | refl => exact ⟨a', .refl, e⟩
  | @tail b c hab hbc ih =>
    obtain ⟨b', h', e'⟩ := ih
    exact ⟨c, h'.tail (dupDev_of_sim (good_dupDevs ha hab) e' hbc), .inl rfl⟩

/-- A `DupReach` from a `Good` term is a `DupDev` step (with a trivial `DevNorm` step), up to
`Sim .nil`. -/
lemma dupDev_of_dupReach {a b : LTerm} (ga : Good a) (h : DupReach a b) :
    ∃ c, DupDev a c ∧ Sim .nil c b ∧ Good c := by
  obtain ⟨c, hc, s⟩ := h
  have gc := good_dupNormSteps ga hc
  exact ⟨c, ⟨c, c, hc, ⟨c, RProjectionPlus.of_par (LabSys.Par.refl gc.1 _), .refl, gc.2.1⟩,
    .of_sim (.inl rfl)⟩, s, gc⟩

end ParPlus

end SPEta
