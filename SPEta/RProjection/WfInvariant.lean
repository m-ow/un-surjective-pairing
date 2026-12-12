import SPEta.RProjection.Development

/-!
# Well-indexed pairs (`Wf`) along the steps of the system

`Wf β t` (`LabTerm.Wf`): every pair `[.,.]_α` at a defined label `ℓ` has `α ≤ ℓ`.

In this file `~` is `Sim`/`SimP`, `[a,b]_α` is `.pair α a b`, `<>` is the label `.nil`, `α ≤ ℓ` is
`Pre α ℓ`, `ℓ ≥ β` on labels is `LabLe β ℓ`, `π`, `π₀`, `π₁` are the constants `.D`, `.F`, `.S`, and
the rules are named as in `Labelled`: `can` is `Cancel`, `δb` is `AppDist`, `λb` is `AbsDist`, `η`
is `EtaN`.

## Main results

* `wf_T`, `SimP.wf`: everything is `Wf` at `.T`, and `~` keeps `Wf`;
* `wf_openTerm` (via `RProjection.wf_lsubst`): opening with a term `Wf` at `<>` keeps `Wf`;
* `wf_rStep`: every `RedRule` step (beta, `π₀`/`π₁`, `LRule`, `RRule`) keeps `Wf`, in any context;
* `wf_normStep`, `wf_reflTransGen_normStep`: every `NormStepAt` step (`can`, `δb`, `λb`, `η`) keeps
  `Wf`, in any context;
* `dupResult_of_dupStep`: after a `DupStep` from a `Wf` term, `NormStepAt` reaches a `Wf` term
  or a fresh pair `[a,a]_α` with `α ≤ β` (`DupResult`);
* `wf_dupStep_nf`: **a `DupStep` followed by `NormStepAt` to normal form keeps `Wf`**, via
  `normStep_confluent_modulo`.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace RProjection

open LabTerm LTerm LabSys LabRename Relation

/-! ## `.T` and `~` -/

/-- Every term is `Wf` at `.T`. -/
lemma wf_T : ∀ t : LTerm, Wf .T t
  | .bvar _ => trivial
  | .fvar _ => trivial
  | .D | .F | .S => trivial
  | .abs t => ⟨trivial, wf_T t⟩
  | .app t u => ⟨trivial, wf_T t, by rw [argLab_T]; exact wf_T u⟩
  | .pair α a b => ⟨.inl rfl, by simp only [compLab, ite_true]; exact wf_T a,
      by simp only [compLab, ite_true]; exact wf_T b⟩

/-- A `SimP` step keeps `Wf`. -/
theorem _root_.SPEta.LabSys.SimP.wf {β : Lab} {a b : LTerm} (h : SimP β a b)
    (ha : Wf β a) : Wf β b := by
  induction h with
  | tpos => exact wf_T _
  | fvar => trivial
  | D | F | S => trivial
  | abs L t t' _ _ ih =>
    obtain ⟨x, hx⟩ := exists_notMem_finset L
    exact ⟨trivial, (wf_openRec 0 x t' _).1 (ih x hx ((wf_openRec 0 x t _).2 ha.2))⟩
  | app hβ h1 _ ih1 ih2 =>
    exact ⟨trivial, ih1 ha.2.1, by rw [← h1.argLab_eq hβ]; exact ih2 ha.2.2⟩
  | pair _ _ _ _ _ ih1 ih2 => exact ⟨ha.1, ih1 ha.2.1, ih2 ha.2.2⟩

/-- `Sim` keeps `Wf`. -/
lemma _root_.SPEta.LabSys.Sim.wf {β : Lab} {a b : LTerm} (h : Sim β a b)
    (ha : Wf β a) : Wf β b := by
  rcases h with rfl | h
  · exact ha
  · exact h.wf ha

/-! ## Substitution -/

/-- Opening with a term `Wf` at `.nil` keeps `Wf`. -/
theorem wf_openTerm {β : Lab} {t u : LTerm} (ht : Wf β t) (hu : Wf .nil u) :
    Wf β (openTerm t u) := by
  obtain ⟨x, hx⟩ := exists_notMem_finset (LTerm.fv t)
  have := RProjection.wf_lsubst x hu (openTerm t (.fvar x)) ((wf_openRec 0 x t β).2 ht)
  unfold LTerm.openTerm at this ⊢
  rwa [lsubst_openTerm_fresh u t 0 hx] at this

/-! ## `RedRule` steps -/

/-- A `RedRule` step at the root keeps `Wf`. -/
theorem wf_rroot {β : Lab} {t t' : LTerm} (h : RedRule β t t') (hw : Wf β t) : Wf β t' := by
  by_cases hβ : β = .T
  · subst hβ; exact wf_T _
  rcases h with h | h | h | h
  · cases h with
    | @mk t u _ _ =>
      have hu : Wf .nil u := by
        have e : argLab (.abs t) β = .nil := by simp [argLab, hβ]
        have := hw.2.2; rw [e] at this; exact this
      exact wf_openTerm hw.2.1.2 hu
  · cases h with
    | @fst t u _ _ =>
      have e : argLab .D (argLab .F β) = β := by simp only [argLab]; exact piFst_cons_false hβ
      have := hw.2.2.2.1.2.2; rw [e] at this; exact this
    | @snd t u _ _ =>
      have e : argLab (.app .D t) (argLab .S β) = β := by
        simp only [argLab]; exact piSnd_cons_true hβ
      have := hw.2.2.2.2; rw [e] at this; exact this
  · cases h with
    | @mk x y hh _ _ _ =>
      have e : argLab .F (argLab .D β) = (β.tail).cons false := by
        simp only [argLab]; rw [piFst_head hβ hh]; rfl
      have := hw.2.1.2.2.2.2; rw [e] at this
      exact wf_mono this (cons_tail_le hβ hh)
  · cases h with
    | @mk x y hh _ _ _ =>
      have e : argLab .S (argLab (.app .D y) β) = (β.tail).cons true := by
        simp only [argLab]; rw [piSnd_head hβ hh]; rfl
      have := hw.2.2.2.2; rw [e] at this
      exact wf_mono this (cons_tail_le hβ hh)

/-- A `RedRule` step in context keeps `Wf`. -/
theorem wf_rStep {β : Lab} {t t' : LTerm} (h : CStep RedRule β t t') (hw : Wf β t) : Wf β t' :=
  wf_cStep headSafe_redRule (fun _ _ _ hr hw => wf_rroot hr hw) h hw

/-! ## `NormStepAt` steps, with `η` -/

/-- An `EtaN` step keeps `Wf`. -/
theorem wf_eta {β : Lab} {t t' : LTerm} (h : EtaN β t t') (hw : Wf β t) : Wf β t' := by
  cases h with
  | @mk L _ m₁ m₂ n _ hx =>
    obtain ⟨x, hxL⟩ := exists_notMem_finset L
    exact (hx x hxL).2.1.wf ((wf_openRec 0 x m₁ _).2 hw.2.2.1)

/-- A `NormStepAt` step keeps `Wf`. -/
theorem wf_normStep {β : Lab} {t t' : LTerm} (h : NormStepAt β t t') (hw : Wf β t) : Wf β t' :=
  wf_cStep headSafe_normRule (fun _ _ _ hr hw => by
    rcases hr with (hr | hr | hr) | hr
    · exact wf_cancel hr hw
    · exact wf_appDist hr hw
    · exact wf_absDist hr hw
    · exact wf_eta hr hw) h hw

/-- `NormStepAt` paths keep `Wf`. -/
theorem wf_reflTransGen_normStep {β : Lab} {t t' : LTerm} (h : ReflTransGen (NormStepAt β) t t')
    (hw : Wf β t) : Wf β t' := by
  induction h with
  | refl => exact hw
  | tail _ h ih => exact wf_normStep h ih

/-! ## A `DupStep` then `NormStepAt` to normal form keeps `Wf`

A `DupStep` alone does not keep `Wf`, but it breaks it only transiently. The fresh pair `[X,X]_α` is
carried by `δb`/`λb` from a fixed head (`π`, `π_i`, `π X`) or a `λ`-body up to the nearest position
where it no longer lowers an argument's label. There, either `α` is the whole label (`β = fin α`),
and the components sit at labels `≥ β`, or `can` undoes it (both components are `X`).
`normStep_confluent_modulo` then carries `Wf` to the normal form. -/

/-- A fresh pair `[a,a]_α` with `α ≤ β` reaches a `Wf` term by `NormStepAt β`: itself, or `a` by
`can`. -/
lemma exists_normSteps_wf_pair_self {β : Lab} (hβ : β ≠ .T) {α : List Bool} {a : LTerm}
    (hpre : Pre α β)
    (hw : Wf β a) : ∃ c, ReflTransGen (NormStepAt β) (.pair α a a) c ∧ Wf β c := by
  by_cases hcan : ∃ i, Pre (α ++ [i]) β
  · obtain ⟨i, hi⟩ := hcan
    refine ⟨a, .single (.root hβ (.inl (.inl ?_))), hw⟩
    have := Cancel.mk (a₀ := a) (a₁ := a) i hi
    cases i <;> simpa using this
  · have e := pre_label hpre hcan
    subst e
    exact ⟨_, .refl, .inr hpre, wf_mono hw (fin_le_comp α false), wf_mono hw (fin_le_comp α true)⟩

/-- What `NormStepAt β` reaches after a `DupStep` from `a` to `c`: a `Wf` term that does not lower
the argument's label (first disjunct), or the pair `[a,a]_α` with `α ≤ β` (second disjunct: the step
created that pair at the root, possibly followed by `δb`/`λb`). -/
def DupResult (β : Lab) (a c : LTerm) : Prop :=
  (∃ c', ReflTransGen (NormStepAt β) c c' ∧ Wf β c' ∧ LabLe (argLab a β) (argLab c' β)) ∨
    ∃ α, Pre α β ∧ ReflTransGen (NormStepAt β) c (.pair α a a)

/-- A `DupResult` from a `Wf` term reaches a `Wf` term by `NormStepAt β`. -/
lemma pRes_close {β : Lab} {a c : LTerm} (hβ : β ≠ .T) (hw : Wf β a) (h : DupResult β a c) :
    ∃ c', ReflTransGen (NormStepAt β) c c' ∧ Wf β c' := by
  rcases h with ⟨c', hc', hW, -⟩ | ⟨α, hpre, hc⟩
  · exact ⟨c', hc', hW⟩
  · obtain ⟨c', hc', hW⟩ := exists_normSteps_wf_pair_self hβ hpre hw
    exact ⟨c', hc.trans hc', hW⟩

/-- A `DupStep` in context from a `Coherent` term `Wf` at `β` gives a `DupResult`. -/
theorem dupResult_of_dupStep : ∀ {β : Lab} {a c : LTerm}, CStep DupStep β a c → Coherent a →
    Wf β a → DupResult β a c := by
  intro β a c h
  induction h with
  | root _ r =>
    intro _ _
    cases r with
    | mk hpre _ => exact .inr ⟨_, hpre, .refl⟩
  | @abs L β t t' hs ih =>
    intro ha hw
    have hβ := CStep.ne_T (CStep.abs L t t' hs)
    obtain ⟨L', hL'⟩ := ha.abs_inv
    fresh z ∉ L ∪ L' ∪ LTerm.fv t ∪ LTerm.fv t' with ⟨zL, zL', zt, zt'⟩
    have hoA := hL' z zL'
    have hoA' := coherent_dupStep (hs z zL) hoA
    rcases ih z zL hoA ((wf_openRec 0 z t β).2 hw.2) with ⟨c', hc', hW, -⟩ | ⟨α, hpre, hc⟩
    · left
      have hlc := (coherent_of_reflTransGen hc' hoA').lc
      have e := openTerm_close (z := z) hlc
      unfold LTerm.openTerm at e
      refine ⟨.abs (LabRename.closeRec 0 z c'), reflTransGen_normStep_abs_close zt' hoA'.lc hc',
        ⟨trivial, (wf_openRec 0 z _ β).1 (by rw [e]; exact hW)⟩, LabLe.refl _⟩
    · right
      refine ⟨α, hpre, (reflTransGen_normStep_abs_close zt' hoA'.lc hc).trans ?_⟩
      have e : LabRename.closeRec 0 z (.pair α (openTerm t (.fvar z)) (openTerm t (.fvar z))) =
          .pair α t t := by
        simp only [LabRename.closeRec, closeRec_openTerm_fvar zt]
      rw [e]
      exact .single (.root (ne_T_of_pre hpre) (.inl (.inr (.inr .mk))))
  | @appL β t t' u hs ih =>
    intro ha hw
    obtain ⟨ht, hu⟩ := Coherent.app_inv ha
    have hβ := CStep.ne_T hs
    by_cases hD : t = .D
    · subst hD
      cases hs with
      | root _ r =>
        cases r with
        | mk hpre _ =>
          exact .inr ⟨_, hpre, .single (.root hβ (.inl (.inr (.inl .mk))))⟩
    rcases ih ht hw.2.1 with ⟨c', hc', hW, hl⟩ | ⟨α, hpre, hc⟩
    · left
      have hnf : ¬ FixedHead (.app t u) := by cases t <;> simp_all [FixedHead]
      refine ⟨.app c' u, reflTransGen_map (fun w => .app w u) (fun _ _ h => .appL h) hc',
        ⟨trivial, hW, wf_mono hw.2.2 hl⟩, ?_⟩
      rw [argLab_of_not_fixed hnf]; simp only [hβ, ite_false]; exact LabLe.nil_le _
    · right
      exact ⟨α, hpre, (reflTransGen_map (fun w => .app w u) (fun _ _ h => .appL h) hc).tail
        (.root hβ (.inl (.inr (.inl .mk))))⟩
  | @appR β t u u' hs ih =>
    intro ha hw
    obtain ⟨ht, hu⟩ := Coherent.app_inv ha
    have hℓ := CStep.ne_T hs
    obtain ⟨c', hc', hW⟩ := pRes_close hℓ hw.2.2 (ih hu hw.2.2)
    left
    refine ⟨.app t c', reflTransGen_map (fun w => .app t w) (fun _ _ h => .appR h) hc',
      ⟨trivial, hw.2.1, hW⟩, ?_⟩
    rw [argLab_app_eq t u c']; exact LabLe.refl _
  | @pairL β α a a' b hs ih =>
    intro ha hw
    obtain ⟨_, haA, _⟩ := ha.pair_inv
    have hℓ := CStep.ne_T hs
    obtain ⟨c', hc', hW⟩ := pRes_close hℓ hw.2.1 (ih haA hw.2.1)
    left
    refine ⟨.pair α c' b, reflTransGen_map (fun w => .pair α w b) (fun _ _ h => .pairL h) hc',
      ⟨hw.1, hW, hw.2.2⟩, ?_⟩
    simp only [argLab]; exact LabLe.refl _
  | @pairR β α a b b' hs ih =>
    intro ha hw
    obtain ⟨_, _, hbA⟩ := ha.pair_inv
    have hℓ := CStep.ne_T hs
    obtain ⟨c', hc', hW⟩ := pRes_close hℓ hw.2.2 (ih hbA hw.2.2)
    left
    refine ⟨.pair α a c', reflTransGen_map (fun w => .pair α a w) (fun _ _ h => .pairR h) hc',
      ⟨hw.1, hw.2.1, hW⟩, ?_⟩
    simp only [argLab]; exact LabLe.refl _

/-- **A `DupStep` followed by `NormStepAt` to normal form keeps `Wf`.** -/
theorem wf_dupStep_nf {β : Lab} {a c b : LTerm} (hg : Coherent a) (hw : Wf β a)
    (h : CStep DupStep β a c) (hb : NormalFormAt β c b) : Wf β b := by
  have hβ := CStep.ne_T h
  obtain ⟨c', hc', hW⟩ := pRes_close hβ hw (dupResult_of_dupStep h hg hw)
  have hgc : Coherent c := (coherent_dupStep h hg)
  obtain ⟨d, e, hbd, hce, de⟩ :=
    normStep_confluent_modulo β c hgc b c' hb.1 hc'
  rw [← NormalAt.eq_of_reflTransGen hb.2 hbd] at de
  exact ((Sim.equivalence β).symm de).wf (wf_reflTransGen_normStep hce hW)

/-- An embedded λβηSP term has no pairs, so it is `Wf` at every label. -/
lemma wf_embed : ∀ (M : PreTerm) (β : Lab), Wf β (embed M)
  | .bvar _, _ => trivial
  | .fvar _, _ => trivial
  | .abs t, β => ⟨trivial, wf_embed t β⟩
  | .app t u, β => ⟨trivial, wf_embed t β, wf_embed u _⟩
  | .D, _ | .F, _ | .S, _ => trivial

end RProjection

end SPEta
