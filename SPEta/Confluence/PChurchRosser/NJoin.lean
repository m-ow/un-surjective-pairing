import SPEta.PProjection.CopyToolbox

/-!
# Closure properties of `NormJoin`

A helper of `PChurchRosser.dupNormSteps_church_rosser`: lemmas on `NormJoin` (defined, with `refl`
and `symm`, in `SPEta.Labelled.Normalization.LocalConfluence`): `trans`, `mono`, `of_sim`, `nf`,
and the `pair`/`app`/`abs_close` congruences.

`NormJoin ℓ x y` is `x ↠ E ~ E' ↞ y`, where `↠` is `ReflTransGen (NormStepAt ℓ)` and `~` is
`Sim ℓ`. On `Coherent` terms it is transitive (by `normStep_confluent_modulo`), it is monotone in
the label (`reflTransGen_normStep_mono`), and it is a congruence (for `app` the argument is
reduced first, then the head; the argument label only goes up along `NormStepAt`,
`argLab_le_reflTransGen_normStep`).
-/

namespace SPEta

open PreTerm (closeRec)

set_option autoImplicit false

namespace PChurchRosser

open LabTerm LTerm LabSys LabRename RProjection PProjection Relation

lemma _root_.SPEta.LabSys.NormJoin.of_sim {ℓ : Lab} {x y : LTerm} (h : Sim ℓ x y) :
    NormJoin ℓ x y :=
  ⟨x, y, .refl, .refl, h⟩

lemma _root_.SPEta.LabSys.NormJoin.trans {ℓ : Lab} {x y z : LTerm} (cy : Coherent y)
    (h1 : NormJoin ℓ x y) (h2 : NormJoin ℓ y z) : NormJoin ℓ x z := by
  obtain ⟨E, E', a, b, s⟩ := h1
  obtain ⟨G, G', c, d, t⟩ := h2
  obtain ⟨u, v, hu, hv, suv⟩ := normStep_confluent_modulo ℓ y (cy) E' G b c
  obtain ⟨u', hu', su⟩ := sim_reflTransGen ((Sim.equivalence _).symm s) hu
  obtain ⟨v', hv', sv⟩ := sim_reflTransGen t hv
  refine ⟨u', v', a.trans hu', d.trans hv', ?_⟩
  exact (Sim.equivalence _).trans ((Sim.equivalence _).symm su)
    ((Sim.equivalence _).trans suv sv)

lemma _root_.SPEta.LabSys.NormJoin.mono {ℓ ℓ' : Lab} {x y : LTerm} (cx : Coherent x)
    (cy : Coherent y) (h : NormJoin ℓ x y) (hle : LabLe ℓ ℓ') : NormJoin ℓ' x y := by
  obtain ⟨E, E', a, b, s⟩ := h
  obtain ⟨c, hc, sc⟩ := RProjection.reflTransGen_normStep_mono a cx hle
  obtain ⟨c', hc', sc'⟩ := RProjection.reflTransGen_normStep_mono b cy hle
  refine ⟨c, c', hc, hc', ?_⟩
  exact (Sim.equivalence _).trans sc
    ((Sim.equivalence _).trans (Sim.mono s hle) ((Sim.equivalence _).symm sc'))

/-- `NormJoin` gives `Sim`-related normal forms. -/
lemma _root_.SPEta.LabSys.NormJoin.nf {ℓ : Lab} {x y xN yN : LTerm} (cx : Coherent x)
    (cy : Coherent y) (h : NormJoin ℓ x y) (hx : NormalFormAt ℓ x xN)
    (hy : NormalFormAt ℓ y yN) : Sim ℓ xN yN := by
  obtain ⟨E, E', a, b, s⟩ := h
  obtain ⟨EN, hF⟩ := exists_normalFormAt ℓ E
  obtain ⟨E'N, hF'⟩ := exists_normalFormAt ℓ E'
  have s1 : Sim ℓ xN EN := NormalFormAt.sim_of_coherent (cx) hx ⟨a.trans hF.1, hF.2⟩
  have s2 : Sim ℓ EN E'N := nf_sim ((coherent_of_reflTransGen a cx)) s hF hF'
  have s3 : Sim ℓ E'N yN := NormalFormAt.sim_of_coherent (cy) ⟨b.trans hF'.1, hF'.2⟩ hy
  exact (Sim.equivalence _).trans s1 ((Sim.equivalence _).trans s2 s3)

/-! ## Congruences -/

lemma _root_.SPEta.LabSys.NormJoin.pair {ℓ : Lab} (hℓ : ℓ ≠ .T) {α : List Bool} {x y x' y' : LTerm}
    (c1 : Coherent (.pair α x y)) (c2 : Coherent (.pair α x' y'))
    (h1 : NormJoin (compLab α false ℓ) x x') (h2 : NormJoin (compLab α true ℓ) y y') :
    NormJoin ℓ (.pair α x y) (.pair α x' y') := by
  obtain ⟨E, E', a, b, s⟩ := h1
  obtain ⟨G, G', c, d, t⟩ := h2
  have r1 : ReflTransGen (NormStepAt ℓ) (.pair α x y) (.pair α E G) :=
    (reflTransGen_map (fun w => .pair α w y) (fun _ _ h => .pairL h) a).trans
      (reflTransGen_map (fun w => .pair α E w) (fun _ _ h => .pairR h) c)
  have r2 : ReflTransGen (NormStepAt ℓ) (.pair α x' y') (.pair α E' G') :=
    (reflTransGen_map (fun w => .pair α w y') (fun _ _ h => .pairL h) b).trans
      (reflTransGen_map (fun w => .pair α E' w) (fun _ _ h => .pairR h) d)
  have cFG := coherent_of_reflTransGen r1 c1
  have cFG' := coherent_of_reflTransGen r2 c2
  obtain ⟨k1, cE, cG⟩ := cFG.pair_inv
  obtain ⟨k2, -, -⟩ := cFG'.pair_inv
  exact ⟨_, _, r1, r2, .inr (.pair hℓ k1 k2 (Sim.toSimP s cE) (Sim.toSimP t cG))⟩

lemma _root_.SPEta.LabSys.NormJoin.app {ℓ : Lab} (hℓ : ℓ ≠ .T) {t u t' u' : LTerm} (ct : Coherent t)
    (cu : Coherent u) (h1 : NormJoin ℓ t t') (h2 : NormJoin (argLab t ℓ) u u')
    (he : argLab t ℓ = argLab t' ℓ) : NormJoin ℓ (.app t u) (.app t' u') := by
  obtain ⟨E, E', a, b, s⟩ := h1
  obtain ⟨U, U', c, d, w⟩ := h2
  have r1 : ReflTransGen (NormStepAt ℓ) (.app t u) (.app E U) :=
    (reflTransGen_map (fun v => .app t v) (fun _ _ h => .appR h) c).trans
      (reflTransGen_map (fun v => .app v U) (fun _ _ h => .appL h) a)
  rw [he] at d
  have r2 : ReflTransGen (NormStepAt ℓ) (.app t' u') (.app E' U') :=
    (reflTransGen_map (fun v => .app t' v) (fun _ _ h => .appR h) d).trans
      (reflTransGen_map (fun v => .app v U') (fun _ _ h => .appL h) b)
  have cE : Coherent E := coherent_of_reflTransGen a ct
  have cU : Coherent U := coherent_of_reflTransGen c cu
  have hle : LabLe (argLab t ℓ) (argLab E ℓ) := argLab_le_reflTransGen_normStep a
  exact ⟨_, _, r1, r2, .inr (.app hℓ (Sim.toSimP s cE) ((Sim.toSimP w cU).mono hle))⟩

/-- A `NormStepAt` chain under `λ`, closed at one variable. -/
lemma reflTransGen_close {ℓ : Lab} (z : ℕ) {v w : LTerm} (hv : v.lc)
    (h : ReflTransGen (NormStepAt ℓ) v w) :
    ReflTransGen (NormStepAt ℓ) (.abs (closeRec 0 z v)) (.abs (closeRec 0 z w)) := by
  have key : ∀ w, ReflTransGen (NormStepAt ℓ) v w →
      w.lc ∧ ReflTransGen (NormStepAt ℓ) (.abs (closeRec 0 z v)) (.abs (closeRec 0 z w)) := by
    intro w hw
    induction hw with
    | refl => exact ⟨hv, .refl⟩
    | tail _ hst ih =>
      obtain ⟨hl, hr⟩ := ih
      refine ⟨normStep_lc hst hl, hr.tail (.abs ∅ _ _ (fun y _ => ?_))⟩
      rw [openRec_closeRec z y hl, openRec_closeRec z y (normStep_lc hst hl)]
      exact normStep_rn z y hst
  exact (key w h).2

lemma _root_.SPEta.LabSys.NormJoin.abs_close {ℓ : Lab} (hℓ : ℓ ≠ .T) (z : ℕ) {v v' : LTerm}
    (cv : Coherent v) (cv' : Coherent v') (h : NormJoin ℓ v v') :
    NormJoin ℓ (.abs (closeRec 0 z v)) (.abs (closeRec 0 z v')) := by
  obtain ⟨E, E', a, b, s⟩ := h
  have cE : Coherent E := coherent_of_reflTransGen a cv
  have cE' : Coherent E' := coherent_of_reflTransGen b cv'
  exact ⟨_, _, reflTransGen_close z cv.lc a, reflTransGen_close z cv'.lc b,
    .inr (simP_abs_close hℓ cE cE'.lc s)⟩

end PChurchRosser

end SPEta
