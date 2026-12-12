import SPEta.Statement

/-!
# Basic syntax of λβηSP: substitution, free variables, congruence of `Conv`

Locally nameless infrastructure over the `PreTerm` of `SPEta.Statement`: fresh names, substitution
of a free variable, closing, the free-variable set `fv`, locally closed terms, and the basic
congruence and inversion lemmas for `Red` and `Conv`.
-/

namespace SPEta

set_option autoImplicit false

lemma exists_notMem_finset (L : Finset ℕ) : ∃ x : ℕ, x ∉ L := by
  by_cases h : L.Nonempty
  · refine ⟨L.max' h + 1, fun hm => ?_⟩
    have := Finset.le_max' L (L.max' h + 1) hm
    omega
  · exact ⟨0, fun hm => h ⟨0, hm⟩⟩

/-- `fresh z ∉ L₁ ∪ … ∪ Lₙ with ⟨h₁, …, hₙ⟩` picks `z` outside the union and splits the
non-membership into one hypothesis `z ∉ Lᵢ` per set. -/
macro "fresh " z:ident " ∉ " s:term " with " pat:Lean.Parser.Tactic.rcasesPatMed : tactic =>
  `(tactic| (obtain ⟨$z, hfresh⟩ := exists_notMem_finset $s
             try simp only [Finset.mem_union, not_or, and_assoc] at hfresh
             obtain $pat:rcasesPatMed := hfresh))

/-- Mapping a reflexive-transitive chain along a step-preserving function. -/
lemma reflTransGen_lift {α : Type} {R S : α → α → Prop} (f : α → α)
    (hf : ∀ a b, R a b → S (f a) (f b))
    {a b : α} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen S (f a) (f b) :=
  Relation.ReflTransGen.lift f hf _ _ h

/-- Monotonicity of the reflexive-transitive closure. -/
lemma reflTransGen_mono {α : Type} {R S : α → α → Prop} (hf : ∀ a b, R a b → S a b) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen S a b :=
  Relation.ReflTransGen.mono hf _ _ h

open PreTerm (openRec openTerm lc)

attribute [local grind =] openRec

lemma PreTerm.openRec_fvar_cancel (t : PreTerm) (i j x : ℕ) (u : PreTerm) (hij : i ≠ j)
    (h : openRec i u (openRec j (.fvar x) t) = openRec j (.fvar x) t) : openRec i u t = t := by
  induction t generalizing i j <;> grind

lemma PreTerm.openRec_lc {t : PreTerm} (ht : lc t) (u : PreTerm) :
    ∀ k : ℕ, openRec k u t = t := by
  induction ht with
  | fvar _ => intro _; rfl
  | D | F | S => intro _; rfl
  | app _ _ iht ihu =>
    intro k
    simp [openRec, iht k, ihu k]
  | abs L body _ ih =>
    intro k
    simp only [openRec, PreTerm.abs.injEq]
    obtain ⟨x, hx⟩ := exists_notMem_finset L
    exact openRec_fvar_cancel body (k + 1) 0 x u (by omega) (ih x hx (k + 1))

open PreTerm (openRec_fvar_cancel openRec_lc)

/-- Variable substitution `[x ~> u] t`. -/
def substVar (x : ℕ) (u : PreTerm) : PreTerm → PreTerm
  | .bvar i  => .bvar i
  | .fvar y  => if y = x then u else .fvar y
  | .abs t   => .abs (substVar x u t)
  | .app t s => .app (substVar x u t) (substVar x u s)
  | .D       => .D
  | .F       => .F
  | .S       => .S

attribute [local grind =] substVar

lemma substVar_openRec (x : ℕ) (u : PreTerm) (hu : lc u) (t : PreTerm) (k : ℕ) (s : PreTerm) :
    substVar x u (openRec k s t) = openRec k (substVar x u s) (substVar x u t) := by
  induction t generalizing k <;> grind [openRec_lc]

lemma substVar_openTerm (x : ℕ) (u : PreTerm) (hu : lc u) (t s : PreTerm) :
    substVar x u (t ^ s) = (substVar x u t) ^ (substVar x u s) :=
  substVar_openRec x u hu t 0 s

/-- Free variables of a pre-term. -/
def PreTerm.fv : PreTerm → Finset ℕ
  | .bvar _  => ∅
  | .fvar x  => {x}
  | .abs t   => fv t
  | .app t u => fv t ∪ fv u
  | .D       | .F       | .S       => ∅

open PreTerm (fv)

attribute [local grind =] fv

lemma substVar_notMem_fv {x : ℕ} {u : PreTerm} {t : PreTerm} (h : x ∉ fv t) :
    substVar x u t = t := by
  induction t <;> grind

lemma substVar_lc (x : ℕ) {u : PreTerm} (hu : lc u) :
    ∀ {t : PreTerm}, lc t → lc (substVar x u t) := by
  intro t ht
  induction ht with
  | fvar y =>
    by_cases hyx : y = x
    · simp [substVar, hyx, hu]
    · simp [substVar, hyx, lc.fvar]
  | D => exact .D
  | F => exact .F
  | S => exact .S
  | app _ _ iht ihu => exact .app iht ihu
  | abs L body _ ih =>
    refine .abs (L ∪ {x}) (substVar x u body) (fun y hy => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    have hsub := substVar_openTerm x u hu body (.fvar y)
    simp only [substVar, hy.2, ↓reduceIte] at hsub
    rw [← hsub]
    exact ih y hy.1

lemma openTerm_lc_body {t u : PreTerm} (ht : lc (.abs t)) (hu : lc u) : lc (t ^ u) := by
  cases ht with
  | abs L _ hbody =>
    fresh x ∉ L ∪ fv t with ⟨hx1, hx2⟩
    have h1 : lc (substVar x u (t ^ PreTerm.fvar x)) := substVar_lc x hu (hbody x hx1)
    rw [substVar_openTerm x u hu, substVar_notMem_fv hx2] at h1
    simpa [substVar] using h1

lemma Red.lc_both {t u : PreTerm} (h : Red t u) : lc t ∧ lc u := by
  induction h with
  | beta h1 h2 => exact ⟨.app h1 h2, openTerm_lc_body h1 h2⟩
  | fst h1 h2 => exact ⟨.app .F (.app (.app .D h1) h2), h1⟩
  | snd h1 h2 => exact ⟨.app .S (.app (.app .D h1) h2), h2⟩
  | sp h1 => exact ⟨.app (.app .D (.app .F h1)) (.app .S h1), h1⟩
  | abs L a b _ ih =>
    exact ⟨.abs L a (fun x hx => (ih x hx).1), .abs L b (fun x hx => (ih x hx).2)⟩
  | @eta t h1 =>
    refine ⟨.abs ∅ _ (fun x _ => ?_), h1⟩
    change lc (openRec 0 (.fvar x) (.app t (.bvar 0)))
    simp only [openRec, openRec_lc h1, ↓reduceIte]
    exact .app h1 (.fvar x)
  | appL _ h2 ih => exact ⟨.app ih.1 h2, .app ih.2 h2⟩
  | appR h1 _ ih => exact ⟨.app h1 ih.1, .app h1 ih.2⟩

/-- Conversion relates a term to itself or two locally closed terms. -/
lemma Conv.eq_or_lc {t u : PreTerm} (h : Conv t u) : t = u ∨ (lc t ∧ lc u) := by
  induction h with
  | red hr => exact .inr hr.lc_both
  | refl _ => exact .inl rfl
  | symm _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ ih1 ih2 =>
    rcases ih1 with rfl | h1
    · exact ih2
    · rcases ih2 with rfl | h2
      · exact .inr h1
      · exact .inr ⟨h1.1, h2.2⟩

lemma Conv.appL {t t' u : PreTerm} (h : Conv t t') (hu : lc u) :
    Conv (.app t u) (.app t' u) := by
  induction h with
  | red hr => exact .red (.appL hr hu)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

lemma Conv.appR {t u u' : PreTerm} (ht : lc t) (h : Conv u u') :
    Conv (.app t u) (.app t u') := by
  induction h with
  | red hr => exact .red (.appR ht hr)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Maintenance of the `Conv` premise `Conv (c x) y` of the labelled `l`/`r` rules (`c = S` for `l`,
`c = F` for `r`) along conversions of `x` and `y`. -/
lemma Conv.lr_cond {c x x' y y' : PreTerm} (hc : lc c) (hx : Conv x x')
    (h : Conv (.app c x) y)
    (hy : Conv y y') : Conv (.app c x') y' :=
  (Conv.appR hc hx).symm.trans (h.trans hy)

lemma Conv.app_cong {t t' u u' : PreTerm} (ht : lc t) (hu' : lc u')
    (h1 : Conv t t') (h2 : Conv u u') : Conv (.app t u) (.app t' u') :=
  .trans (h1.appL (by rcases h2.eq_or_lc with rfl | hs; exacts [hu', hs.1]))
    (h2.appR (by rcases h1.eq_or_lc with rfl | hs; exacts [ht, hs.2]))

lemma Red.substVar (x : ℕ) {w : PreTerm} (hw : lc w) {t u : PreTerm} (h : Red t u) :
    Red ( SPEta.substVar x w t) (SPEta.substVar x w u) := by
  induction h with
  | beta h1 h2 =>
    rw [substVar_openTerm x w hw]
    exact .beta (substVar_lc x hw h1) (substVar_lc x hw h2)
  | fst h1 h2 => exact .fst (substVar_lc x hw h1) (substVar_lc x hw h2)
  | snd h1 h2 => exact .snd (substVar_lc x hw h1) (substVar_lc x hw h2)
  | sp h1 => exact .sp (substVar_lc x hw h1)
  | abs L a b _ ih =>
    refine .abs (L ∪ {x}) (SPEta.substVar x w a) (SPEta.substVar x w b)
        (fun y hy => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    have ha := substVar_openTerm x w hw a (.fvar y)
    have hb := substVar_openTerm x w hw b (.fvar y)
    simp only [SPEta.substVar, hy.2, ↓reduceIte] at ha hb
    rw [← ha, ← hb]
    exact ih y hy.1
  | eta h1 => exact .eta (substVar_lc x hw h1)
  | appL _ h2 ih => exact .appL ih (substVar_lc x hw h2)
  | appR h1 _ ih => exact .appR (substVar_lc x hw h1) ih

/-- Variable closing: replaces `fvar x` with `bvar k`. -/
def PreTerm.closeRec (k x : ℕ) : PreTerm → PreTerm
  | .bvar i  => .bvar i
  | .fvar y  => if y = x then .bvar k else .fvar y
  | .abs t   => .abs (closeRec (k + 1) x t)
  | .app t u => .app (closeRec k x t) (closeRec k x u)
  | .D       => .D
  | .F       => .F
  | .S       => .S

open PreTerm (closeRec)

attribute [local grind =] closeRec

lemma closeRec_openRec_same (x : ℕ) (t : PreTerm) (k : ℕ) (hx : x ∉ fv t) :
    closeRec k x (openRec k (.fvar x) t) = t := by
  induction t generalizing k <;> grind

lemma openRec_closeRec_subst {u : PreTerm} (hu : lc u) (x : ℕ) (s : PreTerm) :
    ∀ k : ℕ, openRec k s (closeRec k x u) = SPEta.substVar x s u := by
  have aux : ∀ (t : PreTerm) (j k : ℕ),
      (∀ m ≥ j, openRec m .D t = t) →
      j ≤ k →
      openRec k s (closeRec k x t) = SPEta.substVar x s t := by
    intro t
    induction t with
    | abs body ih =>
      intro j k hno hjk
      simp only [closeRec, openRec, SPEta.substVar, PreTerm.abs.injEq]
      exact ih (j + 1) (k + 1) (fun m hm => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        have := hno (j + d) (by omega)
        grind) (by omega)
    | _ => intro j k hno hjk; grind
  intro k
  exact aux u 0 k (fun m _ => openRec_lc hu .D m) (Nat.zero_le k)

lemma Conv.abs_cong (L : Finset ℕ) (t t' : PreTerm)
    (h : ∀ x ∉ L, Conv (t ^ PreTerm.fvar x) (t' ^ PreTerm.fvar x)) :
    Conv (.abs t) (.abs t') := by
  obtain ⟨x, hx⟩ := exists_notMem_finset (L ∪ fv t ∪ fv t')
  simp only [Finset.mem_union, not_or] at hx
  have close : ∀ {u v : PreTerm}, Conv u v →
      Conv (.abs (closeRec 0 x u)) (.abs (closeRec 0 x v)) := by
    intro u v huv
    induction huv with
    | @red p q hr =>
      refine .red (.abs ∅ _ _ fun y _ => ?_)
      change Red (openRec 0 (.fvar y) (closeRec 0 x p)) (openRec 0 (.fvar y) (closeRec 0 x q))
      rw [openRec_closeRec_subst hr.lc_both.1, openRec_closeRec_subst hr.lc_both.2]
      exact hr.substVar x (.fvar y)
    | refl _ => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  have hconv := close (h x hx.1.1)
  change Conv (.abs (closeRec 0 x (openRec 0 (.fvar x) t)))
    (.abs (closeRec 0 x (openRec 0 (.fvar x) t'))) at hconv
  rwa [closeRec_openRec_same x t 0 hx.1.2, closeRec_openRec_same x t' 0 hx.2] at hconv

lemma Conv.substVar (x : ℕ) {w1 w2 : PreTerm} (hw1 : lc w1) (hw2 : lc w2) (hw : Conv w1 w2) :
    ∀ {t : PreTerm}, lc t → Conv (SPEta.substVar x w1 t) (SPEta.substVar x w2 t) := by
  intro t ht
  induction ht with
  | fvar y =>
    by_cases hyx : y = x
    · simp [SPEta.substVar, hyx, hw]
    · simp [SPEta.substVar, hyx, Conv.refl]
  | D | F | S => exact .refl _
  | app h1 h2 ih1 ih2 =>
    exact Conv.app_cong (substVar_lc x hw1 h1) (substVar_lc x hw2 h2) ih1 ih2
  | abs L body _ ih =>
    refine Conv.abs_cong (L ∪ {x}) _ _ (fun y hy => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    have h1 := substVar_openTerm x w1 hw1 body (.fvar y)
    have h2 := substVar_openTerm x w2 hw2 body (.fvar y)
    simp only [SPEta.substVar, hy.2, ↓reduceIte] at h1 h2
    rw [← h1, ← h2]
    exact ih y hy.1
lemma NF.app_inv {a b : PreTerm} (hab : lc (.app a b)) (hn : NF (.app a b)) :
    NF a ∧ NF b := by
  cases hab with
  | app ha hb =>
    refine ⟨fun ⟨a', hr⟩ => hn ⟨.app a' b, .appL hr hb⟩,
            fun ⟨b', hr⟩ => hn ⟨.app a b', .appR ha hr⟩⟩

lemma NF.abs_openTerm_fvar {body : PreTerm} (hn : NF (.abs body))
    {x : ℕ} (hx : x ∉ fv body) : NF (body ^ PreTerm.fvar x) := by
  rintro ⟨u, hr⟩
  apply hn
  refine ⟨.abs (closeRec 0 x u), .abs ∅ body (closeRec 0 x u) (fun y _ => ?_)⟩
  have h1 : Red (SPEta.substVar x (.fvar y) (body ^ PreTerm.fvar x))
      (SPEta.substVar x (.fvar y) u) := hr.substVar x (.fvar y)
  rw [substVar_openTerm x (.fvar y) (.fvar y), substVar_notMem_fv hx] at h1
  simp only [SPEta.substVar, ↓reduceIte] at h1
  change Red (body ^ PreTerm.fvar y) (openRec 0 (.fvar y) (closeRec 0 x u))
  rwa [openRec_closeRec_subst hr.lc_both.2]

end SPEta
