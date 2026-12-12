import SPEta.Confluence.ParPlus.WDia
import SPEta.Confluence.Tiling.Assembly

/-!
# The diamond of `DupDev`

`ParPlus.DupDev` is `↠ₚ`, then `DevNorm`, then `DupReach` (`↠ₚ`, then `Sim .nil`); here `↠ₚ` is
`DupNormSteps` and `≡ₚ` is `DupJoin`. The diamond has three pieces:

* `PChurchRosser.dupNormSteps_church_rosser`;
* `devNorm_dupJoin_of_dupNormSteps`: `DevNorm` moves along `↠ₚ`, with `≡ₚ` in the result
  (`Confluence.assemblyInv_step`, iterated); then `dupDev_dupJoin_of_dupJoin`:
  `≡ₚ ; DupDev ⊆ DupDev ; ≡ₚ`;
* `devNorm_diamond_sim`.

## Main results

* `dupDev_diamond`: from a `Good` term, two `DupDev` steps are joined by `DupDev` steps up to `≡ₚ`;
* `dupDev_diamond_sim`: the same up to `Sim .nil`.
-/

namespace SPEta

set_option autoImplicit false

namespace ParPlus

open LabTerm LTerm LabSys Relation RProjection Confluence

lemma dupJoin_refl (a : LTerm) : a ≡ₚ a := ⟨a, a, .refl, .refl, .inl rfl⟩

lemma dupJoin_symm {a b : LTerm} (h : a ≡ₚ b) : b ≡ₚ a :=
  let ⟨x, y, p, q, s⟩ := h; ⟨y, x, q, p, sim_nil_equivalence.symm s⟩

lemma dupJoin_of_dupReach {a b : LTerm} (h : DupReach a b) : a ≡ₚ b :=
  let ⟨c, p, s⟩ := h; ⟨c, b, p, .refl, s⟩

lemma dupJoin_of_sim {a b : LTerm} (s : Sim .nil a b) : a ≡ₚ b := ⟨a, b, .refl, .refl, s⟩

lemma good_devNorm {a b : LTerm} (ha : Good a) (h : DevNorm a b) : Good b :=
  let ⟨_, p, n⟩ := h; good_nf_of_parSplit ha p n

lemma good_dupDev {a b : LTerm} (ha : Good a) (h : DupDev a b) : Good b :=
  let ⟨_, _, p, o, _, q, s⟩ := h
  good_sim (good_dupNormSteps (good_devNorm (good_dupNormSteps ha p) o) q) s

/-- `DevNorm` moves along `↠ₚ`, with `≡ₚ` in the result: if `Good a`, `DevNorm a b` and
`a ↠ₚ a'`, then `DevNorm a' b'` with `b ≡ₚ b'`. -/
theorem devNorm_dupJoin_of_dupNormSteps {a a' b : LTerm} (ha : Good a) (h : DevNorm a b)
    (p : ReflTransGen (DupNormAt .nil) a a') : ∃ b', DevNorm a' b' ∧ b ≡ₚ b' := by
  have key : ∀ x, ReflTransGen (DupNormAt .nil) a x → Good x ∧ AssemblyInv b x := by
    intro x hx
    induction hx with
    | refl => obtain ⟨d, pd, hn⟩ := h; exact ⟨ha, d, b, pd, hn, dupJoin_refl b⟩
    | tail _ hs ih =>
      exact ⟨good_dupNormAt ih.1 hs,
        assemblyInv_step (fun M hw _ hp => RProjectionPlus.parSplit_normPath M hw hp)
          (fun hp hs => RProjectionPlus.parSplit_sim_of_simP hp hs) ih.1 ih.2 hs⟩
  obtain ⟨-, d, dN, pd, hn, e⟩ := key a' p
  exact ⟨dN, ⟨d, pd, hn⟩, e⟩

/-- `≡ₚ ; DupDev ⊆ DupDev ; ≡ₚ`, from a `Good` term. -/
theorem dupDev_dupJoin_of_dupJoin {x y z : LTerm} (hx : Good x) (e : x ≡ₚ y) (h : DupDev x z) :
    ∃ w, DupDev y w ∧ z ≡ₚ w := by
  obtain ⟨h₁, h₂, p1, p2, s12⟩ := e
  obtain ⟨x₁, z₁, px, o, rz⟩ := h
  obtain ⟨r, r', pr, pr', srr⟩ := PChurchRosser.dupNormSteps_church_rosser hx px p1
  have gx₁ := good_dupNormSteps hx px
  obtain ⟨n, on, en⟩ := devNorm_dupJoin_of_dupNormSteps gx₁ o pr
  obtain ⟨r'', p'', s''⟩ := dupNormSteps_sim (good_dupNormSteps hx p1).1 s12 pr'
  obtain ⟨n', on', sn⟩ := devNorm_sim (sim_nil_equivalence.trans srr s'') on
  refine ⟨n', ⟨r'', n', p2.trans p'', on', .of_sim (.inl rfl)⟩, ?_⟩
  exact dupJoin_trans (good_devNorm gx₁ o) (dupJoin_symm (dupJoin_of_dupReach rz))
    (dupJoin_trans (good_devNorm (good_dupNormSteps gx₁ pr) on) en (dupJoin_of_sim sn))

/-- **The diamond of `DupDev`** up to `≡ₚ`, over `Good` terms. -/
theorem dupDev_diamond {a b c : LTerm} (ha : Good a) (hb : DupDev a b) (hc : DupDev a c) :
    ∃ x y, DupDev b x ∧ DupDev c y ∧ x ≡ₚ y := by
  obtain ⟨a₁, b₁, p1, o1, r1⟩ := hb
  obtain ⟨a₂, c₁, p2, o2, r2⟩ := hc
  obtain ⟨h₁, h₂, q1, q2, s⟩ := PChurchRosser.dupNormSteps_church_rosser ha p1 p2
  have g1 := good_dupNormSteps ha p1
  have g2 := good_dupNormSteps ha p2
  have gh := good_dupNormSteps g1 q1
  obtain ⟨u, ou, eu⟩ := devNorm_dupJoin_of_dupNormSteps g1 o1 q1
  obtain ⟨v, ov, ev⟩ := devNorm_dupJoin_of_dupNormSteps g2 o2 q2
  obtain ⟨v', ov', sv⟩ := devNorm_sim (sim_nil_equivalence.symm s) ov
  obtain ⟨x, y, dx, dy, sxy⟩ := devNorm_diamond_sim gh ou ov'
  have eub : u ≡ₚ b := dupJoin_trans (good_devNorm g1 o1) (dupJoin_symm eu)
      (dupJoin_of_dupReach r1)
  have evc : v' ≡ₚ c := dupJoin_trans (good_devNorm (good_dupNormSteps g2 q2) ov)
      (dupJoin_of_sim (sim_nil_equivalence.symm sv))
      (dupJoin_trans (good_devNorm g2 o2) (dupJoin_symm ev) (dupJoin_of_dupReach r2))
  have gu := good_devNorm gh ou
  have gv := good_devNorm gh ov'
  obtain ⟨x', dx', ex⟩ := dupDev_dupJoin_of_dupJoin gu eub dx
  obtain ⟨y', dy', ey⟩ := dupDev_dupJoin_of_dupJoin gv evc dy
  exact ⟨x', y', dx', dy', dupJoin_trans (good_dupDev gu dx) (dupJoin_symm ex)
    (dupJoin_trans (good_dupDev gv dy) (dupJoin_of_sim sxy) ey)⟩

/-- The last `↠ₚ` of `DupDev` absorbs further `DupNormAt .nil` steps. -/
lemma dupDev_dupNormSteps {a b c : LTerm} (ha : Good a) (h : DupDev a b)
    (p : ReflTransGen (DupNormAt .nil) b c) : DupDev a c := by
  have gb := good_dupDev ha h
  obtain ⟨a₁, a₂, p1, o, m, q, s⟩ := h
  obtain ⟨k, pk, sk⟩ := dupNormSteps_sim gb.1 (sim_nil_equivalence.symm s) p
  exact ⟨a₁, a₂, p1, o, k, q.trans pk, sim_nil_equivalence.symm sk⟩

/-- **The diamond of `DupDev`** up to `Sim .nil`, over `Good` terms. -/
theorem dupDev_diamond_sim {a b c : LTerm} (ha : Good a) (hb : DupDev a b) (hc : DupDev a c) :
    ∃ x y, DupDev b x ∧ DupDev c y ∧ Sim .nil x y := by
  obtain ⟨x, y, dx, dy, k, k', px, py, s⟩ := dupDev_diamond ha hb hc
  exact ⟨k, k', dupDev_dupNormSteps (good_dupDev ha hb) dx px,
    dupDev_dupNormSteps (good_dupDev ha hc) dy py, s⟩

end ParPlus

end SPEta
