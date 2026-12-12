import SPEta.RProjection.Basic

/-!
# Steps under substitution and label growth

`subLift`: for any root relation `r` closed under substitution with label growth, a `CStep r` step,
after substituting `u` for `z` and raising the label, is at most one step, up to a final `~`. (When
a position becomes transient, the step turns into `~`.) This is used for the `body` case of the
commutation of `RProjectionPlus.SplitDev` with `NormStepAt`.

In this file `~` is `Sim`, `[a,b]_α` is `.pair α a b`, and `α ≤ β` is `Pre α β`.

## Main results

* `subLift`, the generic lemma;
* `normStep_subLift`: the instance for `NormRule`, with `normRule_lsubst`;
* `dupAny_subLift`: the instance for `DupAny` (a `DupStep` or a `DupPair` step). Substitution can
  turn a `DupStep` on the variable `z` into a `DupPair` step, if `u` is a pair: this is why
  `DupPair` exists;
* `cStep_dupAny_split`: a `DupAny` step in context is a `DupStep` or a `DupPair` step in context.
-/

namespace SPEta

open PreTerm (openTerm)

set_option autoImplicit false

namespace RProjection

open LabTerm LTerm LabSys LabRename RProjection
  Relation

/-! ## Free variables and `Wf` under substitution and renaming -/

attribute [local grind =] LTerm.openRec LTerm.fv lsubst LabRename.closeRec rn

lemma fv_lsubst {x y : ℕ} {u : LTerm} (hu : y ∉ LTerm.fv u) {t : LTerm}
    (h : y ∉ LTerm.fv t) : y ∉ LTerm.fv (lsubst x u t) := by
  induction t <;> grind

theorem wf_lsubst (x : ℕ) {w : LTerm} (hw : Wf .nil w) :
    ∀ (t : LTerm) {β : Lab}, Wf β t → Wf β (lsubst x w t)
  | .bvar _, _, _ => trivial
  | .fvar y, β, _ => by
    by_cases h : y = x
    · simp only [lsubst, h, ite_true]; exact wf_mono hw (LabLe.nil_le _)
    · simp only [lsubst, h, ite_false]; trivial
  | .D, _, _ | .F, _, _ | .S, _, _ => trivial
  | .abs t, _, h => ⟨trivial, wf_lsubst x hw t h.2⟩
  | .app t u, β, h =>
    ⟨trivial, wf_lsubst x hw t h.2.1,
      wf_mono (wf_lsubst x hw u h.2.2) (argLab_le_lsubst x w β t)⟩
  | .pair _ a b, _, h => ⟨h.1, wf_lsubst x hw a h.2.1, wf_lsubst x hw b h.2.2⟩

theorem wf_rn (z y : ℕ) : ∀ (t : LTerm) {β : Lab}, Wf β t → Wf β (rn z y t)
  | .bvar _, _, _ => trivial
  | .fvar w, _, _ => by unfold rn; split <;> trivial
  | .D, _, _ | .F, _, _ | .S, _, _ => trivial
  | .abs t, _, h => ⟨trivial, wf_rn z y t h.2⟩
  | .app t u, β, h => by
    refine ⟨trivial, wf_rn z y t h.2.1, ?_⟩
    have := wf_rn z y u h.2.2
    rw [← argLab_rn z y β t] at this
    exact this
  | .pair _ a b, _, h => ⟨h.1, wf_rn z y a h.2.1, wf_rn z y b h.2.2⟩

/-! ## The generic lemma -/

section Generic

variable {r : Lab → LTerm → LTerm → Prop} {z : ℕ} {u : LTerm}

/-- A step under `λ`, after substituting `u` for `z` and raising the label to `ℓ' ≠ T`, is at
most one step up to a final `~`, if this holds for the opened bodies. -/
theorem subLift_abs
    (hcoh : ∀ {ℓ : Lab} {a b : LTerm}, CStep r ℓ a b → Coherent a → Coherent b)
    (hrn : ∀ z y β t t', r β t t' → r β (rn z y t) (rn z y t'))
    (hu : Coherent u) {L : Finset ℕ} {ℓ ℓ' : Lab} {t t' : LTerm} (hT : ℓ' ≠ .T)
    (hs : ∀ x ∉ L, CStep r ℓ (openTerm t (.fvar x)) (openTerm t' (.fvar x)))
    (ca : Coherent (.abs t))
    (ih : ∀ x ∉ L, Coherent (openTerm t (.fvar x)) →
      ∃ E, ReflGen (CStep r ℓ') (lsubst z u (openTerm t (.fvar x))) E ∧
        Sim ℓ' E (lsubst z u (openTerm t' (.fvar x)))) :
    ∃ E, ReflGen (CStep r ℓ') (lsubst z u (.abs t)) E ∧ Sim ℓ' E (lsubst z u (.abs t')) := by
  have hcoh' : ∀ {ℓ : Lab} {a E : LTerm}, ReflGen (CStep r ℓ) a E → Coherent a → Coherent E :=
    fun h ca => by cases h with | refl => exact ca | single h => exact hcoh h ca
  obtain ⟨L₀, hL₀⟩ := ca.abs_inv
  obtain ⟨y, hy⟩ := exists_notMem_finset
    (L ∪ L₀ ∪ LTerm.fv t ∪ LTerm.fv t' ∪ LTerm.fv u ∪ {z})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
  obtain ⟨⟨⟨⟨⟨yL, yL₀⟩, yt⟩, yt'⟩, yu⟩, yz⟩ := hy
  have co := hL₀ y yL₀
  have eo : ∀ s : LTerm, lsubst z u (openTerm s (.fvar y)) =
      openTerm (lsubst z u s) (.fvar y) := by
    intro s; unfold LTerm.openTerm; exact lsubst_openRec yz hu.lc s 0
  obtain ⟨E₀, hE₀, hs₀⟩ := ih y yL co
  rw [eo] at hE₀ hs₀
  have cE₀ : Coherent E₀ := hcoh' hE₀ (by rw [← eo]; exact coherent_lsubst z hu co)
  have cl' : (openTerm (lsubst z u t') (.fvar y)).lc := by
    rw [← eo]; exact (coherent_lsubst z hu (hcoh (hs y yL) co)).lc
  refine ⟨.abs (LabRename.closeRec 0 y E₀), ?_, .inr ?_⟩
  · cases hE₀ with
    | refl => simp only [lsubst]; rw [closeRec_openTerm_fvar (fv_lsubst yu yt)]
    | single h =>
      exact .single (cStep_abs_close hrn (fv_lsubst yu yt) cE₀.lc h)
  · have := simP_abs_close hT (z := y) cE₀ cl' hs₀
    rwa [closeRec_openTerm_fvar (fv_lsubst yu yt')] at this

/-- A step, after substituting `u` for `z` and raising the label, is at most one step up to a final
`~`. -/
theorem subLift
    (hroot : ∀ {ℓ ℓ' : Lab} {a b : LTerm}, r ℓ a b → Coherent a → LabLe ℓ ℓ' → ℓ' ≠ .T →
      r ℓ' (lsubst z u a) (lsubst z u b))
    (hcoh : ∀ {ℓ : Lab} {a b : LTerm}, CStep r ℓ a b → Coherent a → Coherent b)
    (hpsi : ∀ {ℓ : Lab} {a b : LTerm}, CStep r ℓ a b → Coherent a → Conv (erase a) (erase b))
    (hrn : ∀ z y β t t', r β t t' → r β (rn z y t) (rn z y t'))
    (hu : Coherent u) :
    ∀ {ℓ : Lab} {a b : LTerm}, CStep r ℓ a b → Coherent a → ∀ {ℓ' : Lab}, LabLe ℓ ℓ' →
      ∃ E, ReflGen (CStep r ℓ') (lsubst z u a) E ∧ Sim ℓ' E (lsubst z u b) := by
  have tcase : ∀ {ℓ : Lab} {a b : LTerm}, CStep r ℓ a b → Coherent a →
      ∃ E, ReflGen (CStep r .T) (lsubst z u a) E ∧ Sim .T E (lsubst z u b) := by
    intro ℓ a b h ca
    refine ⟨_, .refl, .inr (.tpos (coherent_lsubst z hu ca) (coherent_lsubst z hu (hcoh h ca)) ?_)⟩
    rw [erase_lsubst, erase_lsubst]
    exact LRSystem.Conv.substVar_of_lc z (erase_lc hu.lc) (hpsi h ca)
  have hcoh' : ∀ {ℓ : Lab} {a E : LTerm}, ReflGen (CStep r ℓ) a E → Coherent a → Coherent E :=
    fun h ca => by cases h with | refl => exact ca | single h => exact hcoh h ca
  intro ℓ a b h
  induction h with
  | @root ℓ t t' hℓ rt =>
    intro ca ℓ' hle
    by_cases hT : ℓ' = .T
    · subst hT; exact tcase (.root hℓ rt) ca
    exact ⟨_, .single (.root hT (hroot rt ca hle hT)), .inl rfl⟩
  | @abs L ℓ t t' hs ih =>
    intro ca ℓ' hle
    by_cases hT : ℓ' = .T
    · subst hT; exact tcase (.abs L t t' hs) ca
    exact subLift_abs hcoh hrn hu hT hs ca fun x hx cx => ih x hx cx hle
  | @appL ℓ t t' v h₀ ih =>
    intro ca ℓ' hle
    by_cases hT : ℓ' = .T
    · subst hT; exact tcase (.appL h₀) ca
    obtain ⟨ct, cv⟩ := Coherent.app_inv ca
    obtain ⟨E, hE, hs⟩ := ih ct hle
    have cE : Coherent E := hcoh' hE (coherent_lsubst z hu ct)
    refine ⟨.app E (lsubst z u v),
      reflGen_map (fun w => .app w (lsubst z u v)) (fun _ _ h => .appL h) hE,
      .inr (.app hT (Sim.toSimP hs cE) (SimP.refl (coherent_lsubst z hu cv) _))⟩
  | @appR ℓ t v v' h₀ ih =>
    intro ca ℓ' hle
    by_cases hT : ℓ' = .T
    · subst hT; exact tcase (.appR h₀) ca
    obtain ⟨ct, cv⟩ := Coherent.app_inv ca
    obtain ⟨E, hE, hs⟩ := ih cv (LabLe.trans (hle.argLab t) (argLab_le_lsubst z u ℓ' t))
    have cE : Coherent E := hcoh' hE (coherent_lsubst z hu cv)
    refine ⟨.app (lsubst z u t) E, reflGen_map (fun w => .app (lsubst z u t) w)
      (fun _ _ h => .appR h) hE,
      .inr (.app hT (SimP.refl (coherent_lsubst z hu ct) _) (Sim.toSimP hs cE))⟩
  | @pairL ℓ α a a' b h₀ ih =>
    intro ca ℓ' hle
    by_cases hT : ℓ' = .T
    · subst hT; exact tcase (.pairL h₀) ca
    obtain ⟨_, c1, c2⟩ := ca.pair_inv
    obtain ⟨E, hE, hs⟩ := ih c1 (hle.compLab α false)
    have cE : Coherent E := hcoh' hE (coherent_lsubst z hu c1)
    have hr := reflGen_map (fun w => LTerm.pair α w (lsubst z u b)) (fun _ _ h => (CStep.pairL h :
      CStep r ℓ' _ _)) hE
    have hrA : Coherent (.pair α E (lsubst z u b)) := hcoh' hr (coherent_lsubst z hu ca)
    have c' : Coherent (.pair α (lsubst z u a') (lsubst z u b)) :=
      coherent_lsubst z hu (hcoh (.pairL h₀ : CStep r ℓ _ _) ca)
    exact ⟨_, hr, .inr (simP_pair hT hrA c' (Sim.toSimP hs cE)
      (SimP.refl (coherent_lsubst z hu c2) _))⟩
  | @pairR ℓ α a b b' h₀ ih =>
    intro ca ℓ' hle
    by_cases hT : ℓ' = .T
    · subst hT; exact tcase (.pairR h₀) ca
    obtain ⟨_, c1, c2⟩ := ca.pair_inv
    obtain ⟨E, hE, hs⟩ := ih c2 (hle.compLab α true)
    have cE : Coherent E := hcoh' hE (coherent_lsubst z hu c2)
    have hr := reflGen_map (fun w => LTerm.pair α (lsubst z u a) w) (fun _ _ h => (CStep.pairR h :
      CStep r ℓ' _ _)) hE
    have hrA : Coherent (.pair α (lsubst z u a) E) := hcoh' hr (coherent_lsubst z hu ca)
    have c' : Coherent (.pair α (lsubst z u a) (lsubst z u b')) :=
      coherent_lsubst z hu (hcoh (.pairR h₀ : CStep r ℓ _ _) ca)
    exact ⟨_, hr, .inr (simP_pair hT hrA c' (SimP.refl (coherent_lsubst z hu c1) _)
      (Sim.toSimP hs cE))⟩

end Generic

/-! ## Local closure and `x`-trees under substitution -/

lemma lc_lsubst (z : ℕ) {u : LTerm} (hu : u.lc) {t : LTerm} (ht : t.lc) : (lsubst z u t).lc := by
  induction ht with
  | fvar x =>
    by_cases h : x = z
    · simp only [lsubst, h, ite_true]; exact hu
    · simp only [lsubst, h, ite_false]; exact .fvar x
  | D => exact .D
  | F => exact .F
  | S => exact .S
  | abs L t _ ih =>
    refine .abs (L ∪ {z}) _ (fun x hx => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    have := ih x hx.1
    unfold LTerm.openTerm at this ⊢
    rwa [lsubst_openRec hx.2 hu] at this
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | pair α _ _ ih1 ih2 => exact .pair α ih1 ih2

lemma xTree_lsubst {x z : ℕ} {u : LTerm} (hxz : x ≠ z) (hu : Coherent u) {ℓ : Lab} {m : LTerm}
    (h : XTree x ℓ m) : XTree x ℓ (lsubst z u m) := by
  induction h with
  | var => simp only [lsubst, hxz, ite_false]; exact .var
  | tconv h1 h2 h3 =>
    refine .tconv h1 (lc_lsubst z hu.lc h2) ?_
    rw [erase_lsubst]
    have := LRSystem.Conv.substVar_of_lc z (erase_lc hu.lc) h3
    simpa [SPEta.substVar, hxz] using this
  | pair _ _ ih1 ih2 => simp only [lsubst]; exact .pair ih1 ih2

/-! ## `NormRule` under substitution -/

/-- `NormRule` is closed under substitution of a `Coherent` term. -/
theorem normRule_lsubst {z : ℕ} {u : LTerm} (hu : Coherent u) {β : Lab} {a b : LTerm}
    (h : NormRule β a b) :
    NormRule β (lsubst z u a) (lsubst z u b) := by
  rcases h with (h | h | h) | h
  · cases h with
    | @mk α a₀ a₁ i hi =>
      have := Cancel.mk (a₀ := lsubst z u a₀) (a₁ := lsubst z u a₁) i hi
      refine .inl (.inl ?_)
      cases i <;> simpa [lsubst] using this
  · cases h; exact .inl (.inr (.inl .mk))
  · cases h; exact .inl (.inr (.inr .mk))
  · cases h with
    | mk L hn hL =>
      simp only [lsubst]
      refine .inr (.mk (L ∪ {z} ∪ LTerm.fv u) (lc_lsubst z hu.lc hn) (fun x hx => ?_))
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
      obtain ⟨⟨xL, xz⟩, xu⟩ := hx
      obtain ⟨xn, hs, ht⟩ := hL x xL
      have eo : ∀ s : LTerm, lsubst z u (openTerm s (.fvar x)) =
          openTerm (lsubst z u s) (.fvar x) := by
        intro s; unfold LTerm.openTerm; exact lsubst_openRec xz hu.lc s 0
      refine ⟨fv_lsubst xu xn, ?_, ?_⟩
      · rw [← eo]
        rcases hs with e | hs
        · rw [e]; exact .inl rfl
        · exact .inr (simP_lsubst z (SimP.refl hu .nil) hs)
      · rw [← eo, ← eo]
        exact XTree.mono (xTree_lsubst xz hu ht) (argLab_le_lsubst z u β _)

/-- `subLift` for `NormStepAt`. -/
theorem normStep_subLift {z : ℕ} {u : LTerm} (hu : Coherent u) {ℓ : Lab} {a b : LTerm}
    (h : NormStepAt ℓ a b) (ca : Coherent a) {ℓ' : Lab} (hle : LabLe ℓ ℓ') :
    ∃ E, ReflGen (NormStepAt ℓ') (lsubst z u a) E ∧ Sim ℓ' E (lsubst z u b) :=
  subLift (r := NormRule) (fun rt _ hle hT => NormRule.mono (normRule_lsubst hu rt) hle hT)
    (fun h ca => coherent_of_normStep h ca) (fun h ca => conv_erase_of_normStep h (ca))
    (fun z y _ _ _ h => normRule_rn z y h) hu h ca hle

/-! ## `DupStep` and `DupPair` under substitution -/

/-- Doubling of a pair: `X → [X,X]_α` with `X` a pair, `α ≤ β`, and `X` `Wf` at `β`. -/
inductive DupPair : Lab → LTerm → LTerm → Prop where
  | mk {β : Lab} {α γ : List Bool} {a b : LTerm} : Pre α β → Wf β (.pair γ a b) →
      DupPair β (.pair γ a b) (.pair α (.pair γ a b) (.pair γ a b))

/-- A `DupStep` or a `DupPair` step. -/
def DupAny (β : Lab) (a b : LTerm) : Prop := DupStep β a b ∨ DupPair β a b

lemma erase_dupAny {β : Lab} {a b : LTerm} (h : DupAny β a b) : erase a = erase b := by
  rcases h with h | h <;> cases h <;> rfl

lemma coherent_dupAny {β : Lab} {a b : LTerm} (h : CStep DupAny β a b)
    (c : Coherent a) : Coherent b :=
  coherent_cStep
    (fun _ _ _ h ht => by rcases h with h | h <;> cases h <;> exact .pair (.refl _) ht ht)
    (fun _ _ _ h _ => by rw [erase_cStep (fun _ _ _ h => erase_dupAny h) h]; exact .refl _) h c

lemma dupAny_rn (z y : ℕ) (β : Lab) (t t' : LTerm) (h : DupAny β t t') :
    DupAny β (rn z y t) (rn z y t') := by
  rcases h with h | h
  · exact .inl (dupStep_rn z y h)
  · cases h with
    | @mk α γ a b hpre hw =>
      have := wf_rn z y _ hw
      exact .inr (by simp only [rn] at this ⊢; exact .mk hpre this)

lemma nonpair_lsubst {z : ℕ} {u t : LTerm} (hn : ∀ γ a b, t ≠ .pair γ a b) (ht : t ≠ .fvar z) :
    ∀ γ a b, lsubst z u t ≠ .pair γ a b := by
  intro γ a b h
  cases t with
  | fvar w =>
    have hw : w ≠ z := fun e => ht (by rw [e])
    simp [lsubst, hw] at h
  | pair γ' a' b' => exact hn γ' a' b' rfl
  | _ => simp [lsubst] at h

theorem dupAny_lsubst {z : ℕ} {u : LTerm} (hW : Wf .nil u) {ℓ ℓ' : Lab} {a b : LTerm}
    (h : DupAny ℓ a b) (hle : LabLe ℓ ℓ') (hT : ℓ' ≠ .T) :
    DupAny ℓ' (lsubst z u a) (lsubst z u b) := by
  rcases h with h | h
  · cases h with
    | mk hpre hn =>
      have hpre' := (hle.resolve_left hT).2 _ hpre
      by_cases ht : a = .fvar z
      · subst ht
        simp only [lsubst, ite_true]
        by_cases hp : ∃ γ a b, u = .pair γ a b
        · obtain ⟨γ, a, b, rfl⟩ := hp
          exact .inr (.mk hpre' (wf_mono hW (LabLe.nil_le _)))
        · push Not at hp; exact .inl (.mk hpre' hp)
      · simp only [lsubst]
        exact .inl (.mk hpre' (nonpair_lsubst hn ht))
  · cases h with
    | @mk α γ a b hpre hw =>
      have hpre' := (hle.resolve_left hT).2 _ hpre
      have := wf_lsubst z hW _ (wf_mono hw hle)
      exact .inr (by simp only [lsubst] at this ⊢; exact .mk hpre' this)

/-- `subLift` for `DupAny`, substituting a term `Wf` at `.nil`. -/
theorem dupAny_subLift {z : ℕ} {u : LTerm} (hu : Coherent u) (hW : Wf .nil u) {ℓ : Lab}
    {a b : LTerm} (h : CStep DupAny ℓ a b) (ca : Coherent a) {ℓ' : Lab} (hle : LabLe ℓ ℓ') :
    ∃ E, ReflGen (CStep DupAny ℓ') (lsubst z u a) E ∧ Sim ℓ' E (lsubst z u b) :=
  subLift (r := DupAny) (fun rt _ hle hT => dupAny_lsubst hW rt hle hT)
    (fun h ca => coherent_dupAny h ca)
    (fun h _ => by rw [erase_cStep (fun _ _ _ h => erase_dupAny h) h]; exact .refl _)
    dupAny_rn hu h ca hle

/-! ## Moving between `CStep` of `DupStep`, `DupPair` and of `DupAny` -/

lemma cStep_map {r r' : Lab → LTerm → LTerm → Prop} (f : ∀ β a b, r β a b → r' β a b) :
    ∀ {β : Lab} {a b : LTerm}, CStep r β a b → CStep r' β a b := by
  intro β a b h
  induction h with
  | root hβ h => exact .root hβ (f _ _ _ h)
  | abs L t t' _ ih => exact .abs L t t' ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | pairL _ ih => exact .pairL ih
  | pairR _ ih => exact .pairR ih

lemma dupPair_rn (z y : ℕ) (β : Lab) (t t' : LTerm) (h : DupPair β t t') :
    DupPair β (rn z y t) (rn z y t') := by
  cases h with
  | @mk α γ a b hpre hw =>
    have := wf_rn z y _ hw
    simp only [rn] at this ⊢; exact .mk hpre this

/-- A `DupAny` step in context is a `DupStep` or a `DupPair` step in context (decided at one fresh
variable). -/
theorem cStep_dupAny_split : ∀ {β : Lab} {a b : LTerm}, CStep DupAny β a b → Coherent a →
    CStep DupStep β a b ∨ CStep DupPair β a b := by
  intro β a b h
  induction h with
  | root hβ h =>
    intro _
    rcases h with h | h
    · exact .inl (.root hβ h)
    · exact .inr (.root hβ h)
  | abs L t t' hs ih =>
    intro ca
    obtain ⟨L₀, hL₀⟩ := ca.abs_inv
    fresh x ∉ L ∪ L₀ ∪ LTerm.fv t ∪ LTerm.fv t' with ⟨xL, xL₀, xt, xt'⟩
    have hl : (openTerm t' (.fvar x)).lc := (coherent_dupAny (hs x xL) (hL₀ x xL₀)).lc
    rcases ih x xL (hL₀ x xL₀) with h | h
    · have := cStep_abs_close (fun z y _ _ _ h => dupStep_rn z y h) xt hl h
      rw [closeRec_openTerm_fvar xt'] at this; exact .inl this
    · have := cStep_abs_close dupPair_rn xt hl h
      rw [closeRec_openTerm_fvar xt'] at this; exact .inr this
  | appL _ ih =>
    intro ca
    rcases ih (Coherent.app_inv ca).1 with h | h
    · exact .inl (.appL h)
    · exact .inr (.appL h)
  | appR _ ih =>
    intro ca
    rcases ih (Coherent.app_inv ca).2 with h | h
    · exact .inl (.appR h)
    · exact .inr (.appR h)
  | pairL _ ih =>
    intro ca
    rcases ih ca.pair_inv.2.1 with h | h
    · exact .inl (.pairL h)
    · exact .inr (.pairL h)
  | pairR _ ih =>
    intro ca
    rcases ih ca.pair_inv.2.2 with h | h
    · exact .inl (.pairR h)
    · exact .inr (.pairR h)

end RProjection

end SPEta
