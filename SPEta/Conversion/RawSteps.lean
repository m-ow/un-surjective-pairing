import SPEta.RProjection.WfInvariant
import SPEta.Labelled.AsInterface

/-!
# Conversions as chains of raw steps

`RawAt β a b` is a raw step at root label `β`: `a` is `Coherent` and `Wf` at `β`, and `a` steps to
`b` by a `RedRule` step in context, a `DupStep` in context, a `NormStepAt` step, or a `SimP` step.

## Main results

* `red_raw_at`: a step `Red M M'` of λβηSP is an `EqvGen (RawAt β)` chain from `embed M` to
  `embed M'`, at every root label `β`;
* `conv_raw`: a conversion `Conv M N` is an `EqvGen (RawAt .nil)` chain from `embed M` to `embed N`.

In this file `ψ` is `erase`, `[a,b]_α` is `.pair α a b`, `<>` is the label `.nil`, `→p`, `→l`, `→r`
are steps by `DupStep`, `LRule`, `RRule`, `η` is `EtaN`, and `π`, `π₀`, `π₁` are the constants `.D`,
`.F`, `.S`.

The proof of `red_raw_ne` is by induction on `Red`:

* at `.T` (the argument of `appR`, and `red_raw_at`): one `SimP.tpos` step (`raw_T`;
  `ψ ∘ embed = id`, so `ψ` converts);
* the β-rule, `π₀`, `π₁` at a defined label: one `RedRule` step (`Beta`, `ProjL`);
* `η` at a defined label: one `NormStepAt` step (`EtaN`, with the `x`-tree `XTree.var`);
* `SP` at a defined label: `LRule` if the label starts with `0`, `RRule` if it starts with `1`, and
  at `<>` the pair trick `Q →p [Q,Q]_<> →r [Q,X]_<> →l [X,X]_<> ←p X` (`raw_sp_nil`);
* contexts `appL`, `appR`, `abs`: raw steps are closed under application contexts, and under `λ` by
  closing a fresh variable (renaming).
-/

namespace SPEta

open PreTerm (openTerm closeRec)

set_option autoImplicit false

namespace Conversion

open LabTerm LTerm LabSys LabRename Relation

/-- A raw step at root label `β`: from a `Coherent` term `Wf` at `β`, a `RedRule` step, a `DupStep`,
a `NormStepAt` step or a `SimP` step. -/
def RawAt (β : Lab) (a b : LTerm) : Prop :=
  Coherent a ∧ Wf β a ∧
    (CStep RedRule β a b ∨ CStep DupStep β a b ∨ NormStepAt β a b ∨ SimP β a b)

/-- Both ends of a raw step are `Coherent`. -/
lemma rawAt_coherent {β : Lab} {a b : LTerm} (h : RawAt β a b) : Coherent a ∧ Coherent b := by
  obtain ⟨ha, -, hs | hs | hs | hs⟩ := h
  · exact ⟨ha, LabSys.coherent_rStep hs ha⟩
  · exact ⟨ha, LabSys.coherent_dupStep hs ha⟩
  · exact ⟨ha, coherent_of_normStep hs ha⟩
  · exact ⟨ha, hs.coherent.2⟩

lemma eqv_map {R S : LTerm → LTerm → Prop} (f : LTerm → LTerm)
    (hf : ∀ a b, R a b → S (f a) (f b)) {a b : LTerm} (h : EqvGen R a b) :
    EqvGen S (f a) (f b) := by
  induction h with
  | rel a b r => exact EqvGen.rel _ _ (hf a b r)
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

/-! ## `embed` -/

lemma embed_openRec_term (s : PreTerm) : ∀ (t : PreTerm) (k : ℕ),
    embed (PreTerm.openRec k s t) = LTerm.openRec k (embed s) (embed t)
  | .bvar i, k => by
    by_cases h : i = k
    · simp [PreTerm.openRec, LTerm.openRec, embed, h]
    · simp [PreTerm.openRec, LTerm.openRec, embed, h]
  | .fvar _, _ => rfl
  | .abs t, k => by simp [PreTerm.openRec, LTerm.openRec, embed, embed_openRec_term s t (k + 1)]
  | .app t u, k => by
    simp [PreTerm.openRec, LTerm.openRec, embed, embed_openRec_term s t k, embed_openRec_term s u k]
  | .D, _ | .F, _ | .S, _ => rfl

lemma embed_openTerm (t s : PreTerm) : embed (t ^ s) = openTerm (embed t) (embed s) :=
  embed_openRec_term s t 0

lemma fv_embed : ∀ M : PreTerm, LabSys.LTerm.fv (embed M) = PreTerm.fv M
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .abs t => by simp [embed, LabSys.LTerm.fv, PreTerm.fv, fv_embed t]
  | .app t u => by simp [embed, LabSys.LTerm.fv, PreTerm.fv, fv_embed t, fv_embed u]
  | .D | .F | .S => rfl

lemma embed_ne_pair (M : PreTerm) : ∀ γ a b, embed M ≠ .pair γ a b := by
  intro γ a b
  cases M <;> simp [embed]

/-! ## Root label `.T` -/

lemma raw_T {M M' : PreTerm} (h : Red M M') : RawAt .T (embed M) (embed M') := by
  obtain ⟨h1, h2⟩ := h.lc_both
  refine ⟨LabSys.coherent_embed h1, RProjection.wf_T _, .inr (.inr (.inr ?_))⟩
  refine .tpos (LabSys.coherent_embed h1) (LabSys.coherent_embed h2) ?_
  rw [erase_embed, erase_embed]
  exact .red h

/-! ## Contexts -/

lemma raw_appL {β : Lab} (hβ : β ≠ .T) {u : LTerm} (cu : Coherent u) (wu : ∀ ℓ, Wf ℓ u)
    {a b : LTerm} (h : RawAt β a b) : RawAt β (.app a u) (.app b u) := by
  obtain ⟨ga, wa, hs⟩ := h
  refine ⟨Coherent.app ga cu, ⟨trivial, wa, wu _⟩, ?_⟩
  rcases hs with hs | hs | hs | hs
  · exact .inl (CStep.appL hs)
  · exact .inr (.inl (CStep.appL hs))
  · exact .inr (.inr (.inl (CStep.appL hs)))
  · exact .inr (.inr (.inr (SimP.app hβ hs (SimP.refl cu _))))

lemma raw_appR {β : Lab} (hβ : β ≠ .T) {t : LTerm} (ct : Coherent t) (wt : Wf β t)
    {a b : LTerm} (h : RawAt (argLab t β) a b) : RawAt β (.app t a) (.app t b) := by
  obtain ⟨ga, wa, hs⟩ := h
  refine ⟨Coherent.app ct ga, ⟨trivial, wt, wa⟩, ?_⟩
  rcases hs with hs | hs | hs | hs
  · exact .inl (CStep.appR hs)
  · exact .inr (.inl (CStep.appR hs))
  · exact .inr (.inr (.inl (CStep.appR hs)))
  · exact .inr (.inr (.inr (SimP.app hβ (SimP.refl ct β) hs)))

lemma wf_close {β : Lab} {x : ℕ} {a : LTerm} (la : a.lc) (wa : Wf β a) :
    Wf β (closeRec 0 x a) := by
  refine (wf_openRec 0 x (closeRec 0 x a) β).1 ?_
  rw [show LTerm.openRec 0 (.fvar x) (closeRec 0 x a) = a from LabSys.openTerm_close la]
  exact wa

lemma cStep_close {r : Lab → LTerm → LTerm → Prop}
    (hr : ∀ z y β t t', r β t t' → r β (rn z y t) (rn z y t'))
    {β : Lab} {x : ℕ} {a b : LTerm} (la : a.lc) (lb : b.lc) (h : CStep r β a b) :
    CStep r β (.abs (closeRec 0 x a)) (.abs (closeRec 0 x b)) := by
  refine CStep.abs ∅ _ _ (fun y _ => ?_)
  rw [openRec_closeRec x y la, openRec_closeRec x y lb]
  exact CStep.rn x y (hr x y) h

lemma raw_abs {β : Lab} (hβ : β ≠ .T) (x : ℕ) {a b : LTerm} (h : RawAt β a b) :
    RawAt β (.abs (closeRec 0 x a)) (.abs (closeRec 0 x b)) := by
  obtain ⟨ca, cb⟩ := rawAt_coherent h
  have la := ca.lc
  have lb := cb.lc
  obtain ⟨ga, wa, hs⟩ := h
  have cabs : Coherent (.abs (closeRec 0 x a)) := by
    refine .abs ∅ _ (fun y _ => ?_)
    rw [openRec_closeRec x y la]
    exact coherent_rn x y ca
  refine ⟨cabs, ⟨trivial, wf_close la wa⟩, ?_⟩
  rcases hs with hs | hs | hs | hs
  · exact .inl (cStep_close (r := RedRule) (fun z y _ _ _ h => LabSys.redRule_rn z y h) la lb hs)
  · exact .inr (.inl
      (cStep_close (r := DupStep) (fun z y _ _ _ h => LabSys.dupStep_rn z y h) la lb hs))
  · exact .inr (.inr (.inl
      (cStep_close (r := NormRule) (fun z y _ _ _ h => normRule_rn z y h) la lb hs)))
  · exact .inr (.inr (.inr (simP_abs_close hβ ca lb (.inr hs))))

/-! ## Root cases at a defined label -/

lemma lc_embed {M : PreTerm} (hM : PreTerm.lc M) : (embed M).lc := (LabSys.coherent_embed hM).lc

lemma raw_rule {β : Lab} (hβ : β ≠ .T) {M M' : PreTerm} (hM : PreTerm.lc M)
    (h : RedRule β (embed M) (embed M')) : RawAt β (embed M) (embed M') :=
  ⟨LabSys.coherent_embed hM, RProjection.wf_embed M β, .inl (.root hβ h)⟩

lemma raw_dupStep {β : Lab} (hβ : β ≠ .T) {M : PreTerm} (hM : PreTerm.lc M) :
    RawAt β (embed M) (.pair [] (embed M) (embed M)) :=
  ⟨LabSys.coherent_embed hM, RProjection.wf_embed M β,
    .inr (.inl (.root hβ (DupStep.mk (pre_nil.2 hβ) (embed_ne_pair M))))⟩

/-- The pair trick at `<>`: `Q →p [Q,Q]_<> →r [Q,X]_<> →l [X,X]_<> ←p X`. -/
lemma raw_sp_nil {t : PreTerm} (ht : PreTerm.lc t) :
    EqvGen (RawAt .nil)
      (embed (.app (.app .D (.app .F t)) (.app .S t))) (embed t) := by
  set M : PreTerm := .app (.app .D (.app .F t)) (.app .S t) with hMdef
  have hM : PreTerm.lc M := .app (.app .D (.app .F ht)) (.app .S ht)
  have hred : Red M t := Red.sp ht
  set Q := embed M with hQ
  set X := embed t with hX
  have cQ : Coherent Q := LabSys.coherent_embed hM
  have cX : Coherent X := LabSys.coherent_embed ht
  have hβ : (Lab.nil : Lab) ≠ .T := nil_ne_T
  have hcQX : Conv (erase Q) (erase X) := by rw [hQ, hX, erase_embed, erase_embed]; exact .red hred
  have hcQQ : Conv (erase Q) (erase Q) := .refl _
  have pre0 : Pre [] (Lab.nil : Lab) := pre_nil.2 hβ
  have wQ : ∀ ℓ, Wf ℓ Q := RProjection.wf_embed M
  have wX : ∀ ℓ, Wf ℓ X := RProjection.wf_embed t
  have hQshape : Q = .app (.app .D (.app .F X)) (.app .S X) := rfl
  have s2 : RawAt .nil (.pair [] Q Q) (.pair [] Q X) := by
    refine ⟨(Coherent.pair hcQQ cQ cQ), ⟨.inr pre0, wQ _, wQ _⟩, .inl ?_⟩
    refine CStep.pairR (CStep.root (by simp [compLab]) ?_)
    refine .inr (.inr (.inr ?_))
    rw [hQshape]
    exact RRule.mk (by simp [compLab, Lab.head]) (lc_embed ht) (.app .F (lc_embed ht)) (.refl _)
  have s3 : RawAt .nil (.pair [] Q X) (.pair [] X X) := by
    refine ⟨(Coherent.pair hcQX cQ cX), ⟨.inr pre0, wQ _, wX _⟩, .inl ?_⟩
    refine CStep.pairL (CStep.root (by simp [compLab]) ?_)
    refine .inr (.inr (.inl ?_))
    rw [hQshape]
    exact LRule.mk (by simp [compLab, Lab.head]) (lc_embed ht) (.app .S (lc_embed ht)) (.refl _)
  exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (raw_dupStep hβ hM))
    (EqvGen.trans _ _ _ (EqvGen.rel _ _ s2)
      (EqvGen.trans _ _ _ (EqvGen.rel _ _ s3)
        (EqvGen.symm _ _ (EqvGen.rel _ _ (raw_dupStep hβ ht)))))

lemma raw_sp {β : Lab} (hβ : β ≠ .T) {t : PreTerm} (ht : PreTerm.lc t) :
    EqvGen (RawAt β) (embed (.app (.app .D (.app .F t)) (.app .S t))) (embed t) := by
  have hM : PreTerm.lc (.app (.app .D (.app .F t)) (.app .S t)) :=
    .app (.app .D (.app .F ht)) (.app .S ht)
  rcases hh : β.head with _ | b
  · rw [Lab.eq_nil_of_head hβ hh]
    exact raw_sp_nil ht
  · cases b
    · refine EqvGen.rel _ _ (raw_rule hβ hM (.inr (.inr (.inl ?_))))
      exact LRule.mk hh (lc_embed ht) (.app .S (lc_embed ht)) (.refl _)
    · refine EqvGen.rel _ _ (raw_rule hβ hM (.inr (.inr (.inr ?_))))
      exact RRule.mk hh (lc_embed ht) (.app .F (lc_embed ht)) (.refl _)

lemma raw_eta {β : Lab} (hβ : β ≠ .T) {t : PreTerm} (ht : PreTerm.lc t) :
    RawAt β (embed (.abs (.app t (.bvar 0)))) (embed t) := by
  have hM : PreTerm.lc (.abs (.app t (.bvar 0))) := (Red.eta ht).lc_both.1
  refine ⟨LabSys.coherent_embed hM, RProjection.wf_embed _ β, .inr (.inr (.inl ?_))⟩
  refine CStep.root hβ (.inr ?_)
  refine EtaN.mk (LabSys.LTerm.fv (embed t)) (lc_embed ht) (fun x hx => ?_)
  have ho : openTerm (embed t) (.fvar x) = embed t := LabRename.openRec_lc (lc_embed ht) _ 0
  refine ⟨hx, ?_, ?_⟩
  · rw [ho]; exact .inl rfl
  · show XTree x _ (openTerm (LTerm.bvar 0) (.fvar x))
    exact XTree.var

/-! ## The induction -/

/-- A λβηSP step is a chain of raw steps between the embedded terms, at every defined root label. -/
lemma red_raw_ne {M M' : PreTerm} (h : Red M M') :
    ∀ β : Lab, β ≠ .T → EqvGen (RawAt β) (embed M) (embed M') := by
  have full : ∀ {N N' : PreTerm}, Red N N' →
      (∀ β : Lab, β ≠ .T → EqvGen (RawAt β) (embed N) (embed N')) →
      ∀ β : Lab, EqvGen (RawAt β) (embed N) (embed N') := by
    intro N N' hr ih β
    by_cases hT : β = .T
    · subst hT; exact EqvGen.rel _ _ (raw_T hr)
    · exact ih β hT
  induction h with
  | @beta t u h1 h2 =>
    intro β hβ
    refine EqvGen.rel _ _ (raw_rule hβ (.app h1 h2) ?_)
    rw [embed_openTerm]
    exact .inl (Beta.mk (lc_embed h1) (lc_embed h2))
  | @fst t u h1 h2 =>
    intro β hβ
    exact EqvGen.rel _ _ (raw_rule hβ (.app .F (.app (.app .D h1) h2))
      (.inr (.inl (.fst (lc_embed h1) (lc_embed h2)))))
  | @snd t u h1 h2 =>
    intro β hβ
    exact EqvGen.rel _ _ (raw_rule hβ (.app .S (.app (.app .D h1) h2))
      (.inr (.inl (.snd (lc_embed h1) (lc_embed h2)))))
  | sp ht =>
    intro β hβ
    exact raw_sp hβ ht
  | eta ht =>
    intro β hβ
    exact EqvGen.rel _ _ (raw_eta hβ ht)
  | abs L t t' _ ih =>
    intro β hβ
    fresh x ∉ L ∪ PreTerm.fv t ∪ PreTerm.fv t' with ⟨hx1, hx2, hx3⟩
    have c := eqv_map (fun a => LTerm.abs (closeRec 0 x a)) (fun a b r => raw_abs hβ x r)
      (ih x hx1 β hβ)
    simp only [embed_openTerm, embed] at c
    have e1 : closeRec 0 x (openTerm (embed t) (.fvar x)) = embed t :=
      closeRec_openTerm_fvar (by rw [fv_embed]; exact hx2)
    have e2 : closeRec 0 x (openTerm (embed t') (.fvar x)) = embed t' :=
      closeRec_openTerm_fvar (by rw [fv_embed]; exact hx3)
    rw [e1, e2] at c
    show EqvGen _ (LTerm.abs (embed t)) (LTerm.abs (embed t'))
    exact c
  | @appL t t' u hr hu ih =>
    intro β hβ
    exact eqv_map (fun a => LTerm.app a (embed u))
      (fun a b r => raw_appL hβ (LabSys.coherent_embed hu) (RProjection.wf_embed u) r) (ih β hβ)
  | @appR t u u' ht hr ih =>
    intro β hβ
    exact eqv_map (fun a => LTerm.app (embed t) a)
      (fun a b r => raw_appR hβ (LabSys.coherent_embed ht) (RProjection.wf_embed t β) r)
      (full hr ih _)

/-- **A λβηSP step is a chain of raw steps** between the embedded terms, at every root label `β`. -/
theorem red_raw_at {M M' : PreTerm} (h : Red M M') (β : Lab) :
    EqvGen (RawAt β) (embed M) (embed M') := by
  by_cases hT : β = .T
  · subst hT; exact EqvGen.rel _ _ (raw_T h)
  · exact red_raw_ne h β hT

/-- **A conversion of λβηSP is a chain of raw steps at `.nil`** between the embedded terms. -/
theorem conv_raw {M N : PreTerm} (h : Conv M N) :
    EqvGen (RawAt .nil) (embed M) (embed N) := by
  induction h with
  | red r => exact red_raw_at r .nil
  | refl t => exact EqvGen.refl _
  | symm _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

end Conversion

end SPEta
