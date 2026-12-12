import SPEta.Labelled.StepKeepsCoherent
import SPEta.Labelled.Normalization.LocalConfluence

/-!
# `~` along `DupStep` steps and normal forms (`dupStep_sim`, `nf_sim`)

On `Coherent` terms, `~` (`Sim β`, with parallel form `SimP β`) is carried along a `DupStep` step
(`dupStep_sim`) and to normal forms (`nf_sim`). Here `[a,b]_α` is `LTerm.pair α a b`, and `ψ` is
`erase`.

## Main results

* `simP_lsubst`, `simP_openTerm`: `~` is closed under substitution of `~`-related terms at `.nil` (a
  substituted variable sits at a label `≥ .nil`, and substitution only raises labels);
* `dupStep_sim`: a `DupStep` step on one side of `SimP β a a'` is matched by a `DupStep` step on the
  other, and the two results have `NormStepAt β`-reducts related by `~` (`TopCase`, `HeadCase`): a
  cancellable duplication is undone by `Cancel`; a non-cancellable one (`β = α`) puts the copies at
  labels `α0, α1 > β`, and if it sits in head position `AppDist`/`AbsDist` carry the pair up to
  where no argument label drops;
* `nf_sim`: `NormalFormAt β` normal forms of `~`-related `Coherent` terms are `~`-related.
-/

namespace SPEta

open PreTerm (openTerm closeRec)

set_option autoImplicit false

namespace LabSys

open LabTerm LTerm LabSys LabRename Relation

/-! ## Labels -/

lemma cons_tail_le {β : Lab} {b : Bool} (hβ : β ≠ .T) (hb : β.head = some b) :
    LabLe ((β.tail).cons b) β := by
  rw [Lab.cons_tail hβ hb]; exact LabLe.refl _

lemma piFst_cons_false {β : Lab} (hβ : β ≠ .T) : (β.cons false).piFst = β := by
  simp [Lab.piFst, Lab.cons_ne_T false hβ, Lab.head_cons false hβ, Lab.tail_cons]

lemma piSnd_cons_true {β : Lab} (hβ : β ≠ .T) : (β.cons true).piSnd = β := by
  simp [Lab.piSnd, Lab.cons_ne_T true hβ, Lab.head_cons true hβ, Lab.tail_cons]

lemma piSnd_cons_false {β : Lab} (hβ : β ≠ .T) : (β.cons false).piSnd = .T := by
  simp [Lab.piSnd, Lab.cons_ne_T false hβ, Lab.head_cons false hβ]

lemma piFst_cons_true {β : Lab} (hβ : β ≠ .T) : (β.cons true).piFst = .T := by
  simp [Lab.piFst, Lab.cons_ne_T true hβ, Lab.head_cons true hβ]

lemma piFst_head {β : Lab} (hβ : β ≠ .T) {b : Bool} (h : β.head = some b) :
    β.piFst = if b then .T else β.tail := by
  cases b <;> simp [Lab.piFst, hβ, h]

lemma piSnd_head {β : Lab} (hβ : β ≠ .T) {b : Bool} (h : β.head = some b) :
    β.piSnd = if b then β.tail else .T := by
  cases b <;> simp [Lab.piSnd, hβ, h]

/-! ## Inversion of `~` -/

lemma _root_.SPEta.LabSys.SimP.app_left {β : Lab} {t u w : LTerm}
    (h : SimP β (.app t u) w) (hβ : β ≠ .T) :
    ∃ t' u', w = .app t' u' ∧ SimP β t t' ∧ SimP (argLab t β) u u' := by
  cases h with
  | tpos => exact absurd rfl hβ
  | app _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

lemma _root_.SPEta.LabSys.SimP.abs_left {β : Lab} {t w : LTerm} (h : SimP β (.abs t) w)
    (hβ : β ≠ .T) :
    ∃ t', w = .abs t' ∧ ∃ L : Finset ℕ,
      ∀ x ∉ L, SimP β (openTerm t (.fvar x)) (openTerm t' (.fvar x)) := by
  cases h with
  | tpos => exact absurd rfl hβ
  | abs L _ _ _ h => exact ⟨_, rfl, L, h⟩

lemma _root_.SPEta.LabSys.SimP.pair_left {β : Lab} {α : List Bool} {a b w : LTerm}
    (h : SimP β (.pair α a b) w) (hβ : β ≠ .T) :
    ∃ a' b', w = .pair α a' b' ∧ Conv (erase a) (erase b) ∧ Conv (erase a') (erase b') ∧
      SimP (compLab α false β) a a' ∧ SimP (compLab α true β) b b' := by
  cases h with
  | tpos => exact absurd rfl hβ
  | pair _ c1 c2 h1 h2 => exact ⟨_, _, rfl, c1, c2, h1, h2⟩

lemma _root_.SPEta.LabSys.SimP.F_left {β : Lab} {w : LTerm} (h : SimP β .F w)
    (hβ : β ≠ .T) : w = .F := by
  cases h with
  | tpos => exact absurd rfl hβ
  | F => rfl

lemma _root_.SPEta.LabSys.SimP.S_left {β : Lab} {w : LTerm} (h : SimP β .S w)
    (hβ : β ≠ .T) : w = .S := by
  cases h with
  | tpos => exact absurd rfl hβ
  | S => rfl

/-- `~` does not relate a non-pair to a pair at a defined label. -/
lemma _root_.SPEta.LabSys.SimP.nonpair {β : Lab} {t t' : LTerm} (h : SimP β t t') (hβ : β ≠ .T)
    (ht : ∀ γ a b, t ≠ .pair γ a b) : ∀ γ a b, t' ≠ .pair γ a b := by
  rintro γ a b rfl
  cases h with
  | tpos => exact hβ rfl
  | pair => exact ht _ _ _ rfl

/-! ## Substitution -/

/-- Substitution only raises the label of an argument. -/
lemma argLab_le_lsubst (x : ℕ) (u : LTerm) (β : Lab) (t : LTerm) :
    LabLe (argLab t β) (argLab (lsubst x u t) β) := by
  by_cases hT : β = .T
  · subst hT; rw [argLab_T, argLab_T]; exact LabLe.refl _
  by_cases hf : FixedHead t
  · have e : argLab (lsubst x u t) β = argLab t β := by
      cases t with
      | D | F | S => rfl
      | app f v => cases f <;> first | rfl | simp [FixedHead] at hf
      | _ => simp [FixedHead] at hf
    rw [e]; exact LabLe.refl _
  · rw [argLab_of_not_fixed hf]; simp only [hT, ite_false]; exact LabLe.nil_le _

/-- `~` is closed under substituting `~`-related terms (related at `.nil`). -/
theorem simP_lsubst (x : ℕ) {u u' : LTerm} (hu : SimP .nil u u') :
    ∀ {β : Lab} {t t' : LTerm}, SimP β t t' → SimP β (lsubst x u t) (lsubst x u' t') := by
  intro β t t' h
  have hl := hu.lc
  have hA := hu.coherent
  induction h with
  | tpos h1 h2 h3 =>
    refine .tpos (coherent_lsubst x hA.1 h1) (coherent_lsubst x hA.2 h2) ?_
    rw [erase_lsubst, erase_lsubst]
    exact (LRSystem.Conv.substVar_of_lc x (erase_lc hl.1) h3).trans
      (Conv.substVar x (erase_lc hl.1) (erase_lc hl.2) hu.conv (erase_lc h2.lc))
  | fvar y hβ =>
    by_cases h : y = x
    · simp only [lsubst, h, ite_true]; exact hu.mono (LabLe.nil_le _)
    · simp only [lsubst, h, ite_false]; exact .fvar y hβ
  | D hβ => exact .D hβ
  | F hβ => exact .F hβ
  | S hβ => exact .S hβ
  | abs L t t' hβ _ ih =>
    refine .abs (L ∪ {x}) _ _ hβ (fun y hy => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    have := ih y hy.1
    unfold LTerm.openTerm at this ⊢
    rwa [lsubst_openRec hy.2 hl.1, lsubst_openRec hy.2 hl.2] at this
  | app hβ _ _ ih1 ih2 => exact .app hβ ih1 (ih2.mono (argLab_le_lsubst x u _ _))
  | pair hβ c1 c2 _ _ ih1 ih2 =>
    refine .pair hβ ?_ ?_ ih1 ih2
    · rw [erase_lsubst, erase_lsubst]; exact LRSystem.Conv.substVar_of_lc x (erase_lc hl.1) c1
    · rw [erase_lsubst, erase_lsubst]; exact LRSystem.Conv.substVar_of_lc x (erase_lc hl.2) c2

/-- `~` under β-reduction: `~`-related bodies opened with `~`-related arguments. -/
lemma simP_openTerm {β : Lab} {t t' u u' : LTerm} (h : SimP β (.abs t) (.abs t')) (hβ : β ≠ .T)
    (hu : SimP .nil u u') : SimP β (openTerm t u) (openTerm t' u') := by
  obtain ⟨_, e, L, h⟩ := h.abs_left hβ
  cases e
  obtain ⟨x, hx⟩ := exists_notMem_finset (L ∪ LTerm.fv t ∪ LTerm.fv t')
  simp only [Finset.mem_union, not_or] at hx
  have := simP_lsubst x hu (h x hx.1.1)
  unfold LTerm.openTerm at this ⊢
  rwa [lsubst_openTerm_fresh u t 0 hx.1.2, lsubst_openTerm_fresh u' t' 0 hx.2] at this

/-! ## `RedRule` steps -/

/-- A `RedRule` redex never has a fixed head. -/
lemma headSafe_redRule : HeadSafe RedRule := by
  intro β t t' h
  rcases h with h | h | h | h <;> cases h <;> simp [FixedHead]

lemma redRule_rn (z y : ℕ) {β : Lab} {t t' : LTerm} (h : RedRule β t t') :
    RedRule β (rn z y t) (rn z y t') := by
  rcases h with h | h | h | h
  · cases h with
    | mk h1 h2 =>
      refine .inl ?_
      have := Beta.mk (β := β) (rn_lc z y h1) (rn_lc z y h2)
      unfold LTerm.openTerm at this ⊢
      rwa [rn_openRec]
  · cases h with
    | fst h1 h2 => exact .inr (.inl (.fst (rn_lc z y h1) (rn_lc z y h2)))
    | snd h1 h2 => exact .inr (.inl (.snd (rn_lc z y h1) (rn_lc z y h2)))
  · cases h with
    | mk hh h1 h2 hc =>
      exact .inr (.inr (.inl (.mk hh (rn_lc z y h1) (rn_lc z y h2) (conv_rn z y hc))))
  · cases h with
    | mk hh h1 h2 hc =>
      exact .inr (.inr (.inr (.mk hh (rn_lc z y h1) (rn_lc z y h2) (conv_rn z y hc))))

/-! ## `DupStep` steps -/

lemma dupStep_rn (z y : ℕ) {β : Lab} {t t' : LTerm} (h : DupStep β t t') :
    DupStep β (rn z y t) (rn z y t') := by
  cases h with
  | @mk α t hp hn =>
    refine .mk hp (fun γ a b e => ?_)
    cases t with
    | pair γ' a' b' => exact hn _ _ _ rfl
    | fvar w => by_cases hw : w = z <;> simp [rn, hw] at e
    | _ => simp [rn] at e

lemma fv_closeRec (z : ℕ) : ∀ (t : LTerm) (k : ℕ), z ∉ LTerm.fv (closeRec k z t)
  | .fvar w, k => by
    by_cases h : w = z
    · simp [LabRename.closeRec, LTerm.fv, h]
    · simp [LabRename.closeRec, LTerm.fv, h, Ne.symm h]
  | .abs t, k => by simpa [LabRename.closeRec, LTerm.fv] using fv_closeRec z t (k + 1)
  | .app t u, k => by
    simp [LabRename.closeRec, LTerm.fv, fv_closeRec z t k, fv_closeRec z u k]
  | .pair _ a b, k => by
    simp [LabRename.closeRec, LTerm.fv, fv_closeRec z a k, fv_closeRec z b k]
  | .bvar _, _ => by simp [LabRename.closeRec, LTerm.fv]
  | .D, _ | .F, _ | .S, _ => by simp [LabRename.closeRec, LTerm.fv]

lemma openTerm_close {z : ℕ} {w : LTerm} (hw : w.lc) : openTerm (closeRec 0 z w) (.fvar z) = w := by
  rw [openRec_closeRec z z hw, rn_self]

/-- A `NormStepAt` reduction under `λ`, from one fresh variable, for a term given opened. -/
lemma reflTransGen_normStep_abs_close_of_lc {ℓ : Lab} {z : ℕ} {w d : LTerm} (hw : w.lc)
    (h : ReflTransGen (NormStepAt ℓ) w d) :
    ReflTransGen (NormStepAt ℓ) (.abs (closeRec 0 z w)) (.abs (closeRec 0 z d)) :=
  reflTransGen_normStep_abs_close (fv_closeRec z w 0) (by rw [openTerm_close hw]; exact hw)
    (by rw [openTerm_close hw]; exact h)

lemma conv_reflTransGen_normStep {ℓ : Lab} {x d : LTerm} (hx : Coherent x)
    (h : ReflTransGen (NormStepAt ℓ) x d) :
    Conv (erase x) (erase d) := by
  induction h with
  | refl => exact .refl _
  | tail h₁ h₂ ih => exact ih.trans (conv_erase_of_normStep h₂ ((coherent_of_reflTransGen h₁ hx)))

lemma erase_dupStep {β : Lab} {t t' : LTerm} (h : CStep DupStep β t t') : erase t = erase t' :=
  erase_cStep (fun _ _ _ h => h.erase_eq) h

/-- The copies of a non-cancellable duplication sit above the redex: `α < α0, α1`. -/
lemma fin_le_comp (α : List Bool) (i : Bool) : LabLe (.fin α) (compLab α i (.fin α)) := by
  refine .inr ⟨by simp, fun γ hγ => ?_⟩
  simp only [compLab, reduceCtorEq, ite_false, Pre] at hγ ⊢
  exact hγ.trans (List.prefix_append α [i])

lemma labLe_snoc (α : List Bool) (i : Bool) : LabLe (.fin α) (.fin (α ++ [i])) := by
  simpa [compLab] using fin_le_comp α i

lemma head_simP {α : List Bool} {a a' : LTerm} (hs : SimP (.fin α) a a') :
    SimP (.fin α) (.pair α a a) (.pair α a' a') :=
  .pair (by simp) (.refl _) (.refl _) (hs.mono (fin_le_comp α false)) (hs.mono (fin_le_comp α true))

/-- The results `c` and `c'` of matching `DupStep` steps reduce by `NormStepAt β` to `~`-related
`d` and `d'`; the argument label of `d` is no lower than that of `a`, and `d` is `π` if `a` is. -/
def TopCase (β : Lab) (a c c' : LTerm) : Prop :=
  ∃ d d', ReflTransGen (NormStepAt β) c d ∧ ReflTransGen (NormStepAt β) c' d' ∧ SimP β d d' ∧
    LabLe (argLab a β) (argLab d β) ∧ (a = .D → d = .D)

/-- A non-cancellable `DupStep` in head position, carried up by `AppDist`/`AbsDist`: both sides
reduce to the pair of the original terms, at the label `α` of the pair (no room for `Cancel`). -/
def HeadCase (β : Lab) (a a' c c' : LTerm) : Prop :=
  ∃ α, β = .fin α ∧ ReflTransGen (NormStepAt β) c (.pair α a a) ∧
    ReflTransGen (NormStepAt β) c' (.pair α a' a')

lemma topOrHeadCase_sim {β : Lab} {a a' c c' : LTerm} (hs : SimP β a a')
    (H : TopCase β a c c' ∨ HeadCase β a a' c c') :
    ∃ d d', ReflTransGen (NormStepAt β) c d ∧ ReflTransGen (NormStepAt β) c' d' ∧ SimP β d d' := by
  rcases H with ⟨d, d', h1, h2, h3, -⟩ | ⟨α, rfl, h1, h2⟩
  · exact ⟨d, d', h1, h2, h3⟩
  · exact ⟨_, _, h1, h2, head_simP hs⟩

/-- A `DupStep` step under `λ` is matched across `SimP` if the steps of the opened bodies are. -/
lemma dupStep_sim_abs (L : Finset ℕ) {β : Lab} {t t₁ : LTerm}
    (hst : ∀ x ∉ L, CStep DupStep β (openTerm t (.fvar x)) (openTerm t₁ (.fvar x)))
    (ih : ∀ x ∉ L, ∀ {a' : LTerm}, SimP β (openTerm t (.fvar x)) a' →
      ∃ c', CStep DupStep β a' c' ∧ (TopCase β (openTerm t (.fvar x)) (openTerm t₁ (.fvar x)) c' ∨
        HeadCase β (openTerm t (.fvar x)) a' (openTerm t₁ (.fvar x)) c')) :
    ∀ {a' : LTerm}, SimP β (.abs t) a' → ∃ c', CStep DupStep β a' c' ∧
      (TopCase β (.abs t) (.abs t₁) c' ∨ HeadCase β (.abs t) a' (.abs t₁) c') := by
  intro a' hs
  have hβ := CStep.ne_T (CStep.abs L t t₁ hst)
  obtain ⟨s', rfl, L', hL'⟩ := hs.abs_left hβ
  fresh z ∉ L ∪ L' ∪ LTerm.fv t ∪ LTerm.fv t₁ ∪ LTerm.fv s' with ⟨hzL, hzL', hzt, hzt₁, hzs'⟩
  have hsz := hL' z hzL'
  obtain ⟨w, hw, H⟩ := ih z hzL hsz
  have hwA : Coherent w := coherent_dupStep hw hsz.coherent.2
  have ht₁A : Coherent (openTerm t₁ (.fvar z)) := coherent_dupStep (hst z hzL) hsz.coherent.1
  refine ⟨_, cStep_abs_close (fun z y _ _ _ h => dupStep_rn z y h) hzs' hwA.lc hw, ?_⟩
  rcases H with ⟨d, d', hd, hd', hsd, -, -⟩ | ⟨α, e, hc, hc'⟩
  · refine .inl
      ⟨_, _, reflTransGen_normStep_abs_close hzt₁ ht₁A.lc hd,
      reflTransGen_normStep_abs_close_of_lc hwA.lc hd',
      simP_abs_close hβ (coherent_of_reflTransGen hd ht₁A) hsd.lc.2 (.inr hsd),
      LabLe.refl _, fun h => by cases h⟩
  · have hlb : ∀ u : LTerm, NormStepAt β (.abs (.pair α u u)) (.pair α (.abs u) (.abs u)) :=
      fun u => .root hβ (.inl (.inr (.inr .mk)))
    have e1 : closeRec 0 z (.pair α (openTerm t (.fvar z)) (openTerm t (.fvar z))) =
        .pair α t t := closeRec_openTerm_fvar (s := .pair α t t) (by simp [LTerm.fv, hzt])
    have e2 : closeRec 0 z (.pair α (openTerm s' (.fvar z)) (openTerm s' (.fvar z))) =
        .pair α s' s' := closeRec_openTerm_fvar (s := .pair α s' s') (by simp [LTerm.fv, hzs'])
    have k1 := reflTransGen_normStep_abs_close hzt₁ ht₁A.lc hc
    have k2 := reflTransGen_normStep_abs_close_of_lc (z := z) hwA.lc hc'
    rw [e1] at k1
    rw [e2] at k2
    exact .inr ⟨α, e, k1.tail (hlb t), k2.tail (hlb s')⟩

/-- A `DupStep` step in the function of an application is matched across `SimP` if the step of
the function is. -/
lemma dupStep_sim_appL {β : Lab} {t t₁ u : LTerm} (h₀ : CStep DupStep β t t₁)
    (ih : ∀ {a' : LTerm}, SimP β t a' →
      ∃ c', CStep DupStep β a' c' ∧ (TopCase β t t₁ c' ∨ HeadCase β t a' t₁ c')) :
    ∀ {a' : LTerm}, SimP β (.app t u) a' → ∃ c', CStep DupStep β a' c' ∧
      (TopCase β (.app t u) (.app t₁ u) c' ∨ HeadCase β (.app t u) a' (.app t₁ u) c') := by
  intro a' hs
  have hβ := CStep.ne_T h₀
  obtain ⟨t', u', rfl, h1, h2⟩ := hs.app_left hβ
  obtain ⟨c₁, hc, H⟩ := ih h1
  refine ⟨_, .appL hc, ?_⟩
  have mapL : ∀ {x y : LTerm} (v : LTerm), ReflTransGen (NormStepAt β) x y →
      ReflTransGen (NormStepAt β) (.app x v) (.app y v) :=
    fun v h => reflTransGen_map (fun x => .app x v) (fun _ _ h => CStep.appL h) h
  rcases H with ⟨d, d', hd, hd', hsd, hlab, hD⟩ | ⟨α, e, hc1, hc1'⟩
  · refine .inl ⟨_, _, mapL u hd, mapL u' hd',
      .app hβ hsd (h2.mono hlab), ?_, fun h => by cases h⟩
    by_cases htD : t = .D
    · rw [hD htD, htD]; exact LabLe.refl _
    · have hf : ¬ FixedHead (.app t u) := by cases t <;> simp_all [FixedHead]
      rw [argLab_of_not_fixed hf]; simp only [hβ, ite_false]; exact LabLe.nil_le _
  · have hdb : ∀ x v : LTerm, NormStepAt β (.app (.pair α x x) v)
      (.pair α (.app x v) (.app x v)) :=
      fun _ _ => .root hβ (.inl (.inr (.inl .mk)))
    exact .inr ⟨α, e, (mapL u hc1).tail (hdb t u), (mapL u' hc1').tail (hdb t' u')⟩

/-- **One `DupStep` step is matched across `SimP`**, with results as in `TopCase` or `HeadCase`. -/
theorem dupStep_sim : ∀ {β : Lab} {a c : LTerm}, CStep DupStep β a c → ∀ {a' : LTerm},
    SimP β a a' → ∃ c', CStep DupStep β a' c' ∧ (TopCase β a c c' ∨ HeadCase β a a' c c') := by
  intro β a c h
  induction h with
  | @root β t c hβ hp =>
    intro a' hs
    cases hp with
    | @mk α _ hpre hn =>
      refine ⟨_, .root hβ (.mk hpre (hs.nonpair hβ hn)), ?_⟩
      by_cases hc : ∃ i, Pre (α ++ [i]) β
      · obtain ⟨i, hi⟩ := hc
        have step : ∀ u : LTerm, NormStepAt β (.pair α u u) u := fun u => by
          cases i
          · exact normStep_cancel_left hβ hi
          · exact normStep_cancel_right hβ hi
        exact .inl ⟨_, a', .single (step _), .single (step a'), hs, LabLe.refl _, fun h => h⟩
      · exact .inr ⟨α, pre_label hpre hc, .refl, .refl⟩
  | abs L t t₁ hst ih => exact dupStep_sim_abs L hst ih
  | appL h₀ ih => exact dupStep_sim_appL h₀ ih
  | @appR β t u u₁ h₀ ih =>
    intro a' hs
    have hβ := CStep.ne_T (r := DupStep) (.appR h₀)
    obtain ⟨t', u', rfl, h1, h2⟩ := hs.app_left hβ
    obtain ⟨c₁, hc, H⟩ := ih h2
    have e : argLab t' β = argLab t β := (h1.argLab_eq hβ β).symm
    refine ⟨_, .appR (by rw [e]; exact hc), ?_⟩
    obtain ⟨d, d', hd, hd', hsd⟩ := topOrHeadCase_sim h2 H
    refine .inl ⟨_, _, reflTransGen_map (fun x => .app t x) (fun _ _ h => CStep.appR h) hd,
      reflTransGen_map (fun x => .app t' x) (fun _ _ h => CStep.appR (by rw [e]; exact h)) hd',
      .app hβ h1 hsd, by rw [argLab_app_eq t u d]; exact LabLe.refl _, fun h => by cases h⟩
  | @pairL β α x x₁ y h₀ ih =>
    intro a' hs
    have hβ := CStep.ne_T (r := DupStep) (.pairL (b := .D) h₀)
    obtain ⟨x', y', rfl, c1, c2, h1, h2⟩ := hs.pair_left hβ
    obtain ⟨c₁, hc, H⟩ := ih h1
    refine ⟨_, .pairL hc, ?_⟩
    obtain ⟨d, d', hd, hd', hsd⟩ := topOrHeadCase_sim h1 H
    have hx₁ : Coherent x₁ := coherent_dupStep h₀ h1.coherent.1
    have hc₁ : Coherent c₁ := coherent_dupStep hc h1.coherent.2
    refine .inl ⟨_, _, reflTransGen_map (fun v => .pair α v y) (fun _ _ h => CStep.pairL h) hd,
      reflTransGen_map (fun v => .pair α v y') (fun _ _ h => CStep.pairL h) hd',
      .pair hβ ?_ ?_ hsd h2, LabLe.refl _,
      fun h => by cases h⟩
    · exact (conv_reflTransGen_normStep hx₁ hd).symm.trans (by rw [← erase_dupStep h₀]; exact c1)
    · exact (conv_reflTransGen_normStep hc₁ hd').symm.trans (by rw [← erase_dupStep hc]; exact c2)
  | @pairR β α x y y₁ h₀ ih =>
    intro a' hs
    have hβ := CStep.ne_T (r := DupStep) (.pairR (a := .D) h₀)
    obtain ⟨x', y', rfl, c1, c2, h1, h2⟩ := hs.pair_left hβ
    obtain ⟨c₁, hc, H⟩ := ih h2
    refine ⟨_, .pairR hc, ?_⟩
    obtain ⟨d, d', hd, hd', hsd⟩ := topOrHeadCase_sim h2 H
    have hy₁ : Coherent y₁ := coherent_dupStep h₀ h2.coherent.1
    have hc₁ : Coherent c₁ := coherent_dupStep hc h2.coherent.2
    refine .inl ⟨_, _, reflTransGen_map (fun v => .pair α x v) (fun _ _ h => CStep.pairR h) hd,
      reflTransGen_map (fun v => .pair α x' v) (fun _ _ h => CStep.pairR h) hd',
      .pair hβ ?_ ?_ h1 hsd, LabLe.refl _,
      fun h => by cases h⟩
    · exact c1.trans ((by rw [erase_dupStep h₀]; exact conv_reflTransGen_normStep hy₁ hd))
    · exact c2.trans ((by rw [erase_dupStep hc]; exact conv_reflTransGen_normStep hc₁ hd'))

/-! ## Normal forms of `~`-related terms -/

/-- `NormalFormAt β` normal forms of `~`-related `Coherent` terms are `~`-related: `simNormComm`
carries the reduction across `~` (keeping normality), and `NormalFormAt.sim_of_coherent` makes
normal forms unique modulo `~`. -/
theorem nf_sim {β : Lab} {c c' b b' : LTerm} (hc : Coherent c) (hs : Sim β c c')
    (hb : NormalFormAt β c b) (hb' : NormalFormAt β c' b') : Sim β b b' := by
  obtain ⟨b₁, h1, e1⟩ := Rewriting.exists_reflTransGen_modulo (simNormComm β) hs hb.1
  have hn : NormalAt β b₁ := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, -⟩ := simNormComm β _ _ _ ((Sim.equivalence β).symm e1) hx
    exact hb.2 ⟨y, hy⟩
  exact (Sim.equivalence β).trans e1 (NormalFormAt.sim_of_coherent (hc.sim hs) ⟨h1, hn⟩ hb')

end LabSys

end SPEta
