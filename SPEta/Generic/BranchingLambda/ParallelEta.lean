import SPEta.Generic.BranchingLambda.Basic
import Mathlib.Data.Finset.Max

/-!
# Parallel η on `Term ι`, and confluence of β ∪ η

`PE` is parallel η-reduction: `λ. (↑t) 0 ⇒ t`, where `↑t = ren Nat.succ t`, so the bound group `0`
does not occur in `↑t`.

## Main results

* `PE.diamond`: `PE` has the diamond property.
* `par_pe_commute`: parallel β (`Par`, from `SPEta.Generic.BranchingLambda.Basic`) and `PE` commute.
* `be_diamond`, `be_confluence`, `be_common_reduct`: `BE = Par ∪ PE` has the diamond property, is
  confluent, and `EqvGen BE`-related terms have a common reduct.
-/

namespace SPEta

set_option autoImplicit false

namespace BranchingLambda

variable {ι : Type}

/-- The family of bound variables of group `0`. -/
def var0 : ι → Term ι := fun i => .bvar 0 i

/-- Parallel η-reduction. -/
inductive PE : Term ι → Term ι → Prop
  | bvar (n : Nat) (i : ι) : PE (.bvar n i) (.bvar n i)
  | fvar (n : Nat) (i : ι) : PE (.fvar n i) (.fvar n i)
  | abs {t u : Term ι} : PE t u → PE (.abs t) (.abs u)
  | app {t u : Term ι} {a b : ι → Term ι} :
      PE t u → (∀ i, PE (a i) (b i)) → PE (.app t a) (.app u b)
  | eta {t u : Term ι} : PE t u → PE (.abs (.app (ren Nat.succ t) var0)) u

/-! ## Renaming arithmetic -/

/-- `k`-fold lifting of a renaming. -/
def liftN : Nat → (Nat → Nat) → Nat → Nat
  | 0, f => f
  | k + 1, f => liftRen (liftN k f)

theorem liftRen_apply (f : Nat → Nat) (n : Nat) :
    liftRen f n = if n = 0 then 0 else f (n - 1) + 1 := by
  cases n <;> simp [liftRen]

theorem liftN_apply (k : Nat) (f : Nat → Nat) (n : Nat) :
    liftN k f n = if n < k then n else k + f (n - k) := by
  induction k generalizing n with
  | zero => simp [liftN]
  | succ k ih =>
    cases n with
    | zero => simp [liftN, liftRen]
    | succ n =>
      have e : n + 1 - (k + 1) = n - k := by omega
      simp only [liftN, liftRen, ih, e]
      split_ifs <;> omega

/-- If `ren (liftN k (liftRen ρ)) t₁ = ren (liftN k succ) t₀`, then the group `k` does not occur
in `t₁`, so `t₁` is a shift of some `t₁'`. -/
theorem ren_unshift : ∀ (t₁ t₀ : Term ι) (k : Nat) (ρ : Nat → Nat),
    ren (liftN k (liftRen ρ)) t₁ = ren (liftN k Nat.succ) t₀ →
    ∃ t₁', t₁ = ren (liftN k Nat.succ) t₁' ∧ t₀ = ren (liftN k ρ) t₁'
  | .bvar n i, t₀, k, ρ, h => by
    cases t₀ with
    | bvar m j =>
      simp only [ren, Term.bvar.injEq] at h
      obtain ⟨hnm, rfl⟩ := h
      rw [liftN_apply, liftN_apply, liftRen_apply] at hnm
      by_cases hn : n < k
      · refine ⟨.bvar n i, ?_, ?_⟩
        · simp only [ren, liftN_apply, ite_eq_left hn]
        · simp only [ren, liftN_apply, ite_eq_left hn]
          simp only [ite_eq_left hn] at hnm
          split_ifs at hnm <;> simp_all
          omega
      · simp only [ite_eq_right hn] at hnm
        by_cases hnk : n - k = 0
        · simp only [ite_eq_left hnk] at hnm
          split_ifs at hnm <;> omega
        · simp only [ite_eq_right hnk] at hnm
          refine ⟨.bvar (n - 1) i, ?_, ?_⟩
          · simp only [ren, liftN_apply]
            split_ifs <;> simp <;> omega
          · simp only [ren, liftN_apply, Term.bvar.injEq, and_true]
            have e : n - 1 - k = n - k - 1 := by omega
            split_ifs at hnm ⊢ <;> simp only [e] at * <;> omega
    | fvar _ _ => simp [ren] at h
    | abs _ => simp [ren] at h
    | app _ _ => simp [ren] at h
  | .fvar n i, t₀, k, ρ, h => by
    cases t₀ with
    | fvar m j =>
      simp only [ren, Term.fvar.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.fvar n i, rfl, rfl⟩
    | bvar _ _ => simp [ren] at h
    | abs _ => simp [ren] at h
    | app _ _ => simp [ren] at h
  | .abs t, t₀, k, ρ, h => by
    cases t₀ with
    | abs t₀ =>
      simp only [ren, Term.abs.injEq] at h
      obtain ⟨t', h1, h2⟩ := ren_unshift t t₀ (k + 1) ρ h
      exact ⟨.abs t', by rw [h1]; rfl, by rw [h2]; rfl⟩
    | bvar _ _ => simp [ren] at h
    | fvar _ _ => simp [ren] at h
    | app _ _ => simp [ren] at h
  | .app t a, t₀, k, ρ, h => by
    cases t₀ with
    | app t₀ b =>
      simp only [ren, Term.app.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨t', e1, e2⟩ := ren_unshift t t₀ k ρ h1
      have h2' : ∀ i, ∃ x, a i = ren (liftN k Nat.succ) x ∧ b i = ren (liftN k ρ) x :=
        fun i => ren_unshift (a i) (b i) k ρ (congrFun h2 i)
      choose a' ha' using h2'
      refine ⟨.app t' a', ?_, ?_⟩
      · simp only [ren, ← e1]
        congr 1; funext i; exact (ha' i).1
      · simp only [ren, ← e2]
        congr 1; funext i; exact (ha' i).2
    | bvar _ _ => simp [ren] at h
    | fvar _ _ => simp [ren] at h
    | abs _ => simp [ren] at h

theorem ren_succ_injective {t u : Term ι} (a : ι → Term ι)
    (h : ren Nat.succ t = ren Nat.succ u) : t = u := by
  have := congrArg (fun s => contract s a) h
  simpa only [contract_ren_succ] using this

theorem contract_lift_succ_var0 (r : Term ι) :
    contract (ren (liftRen Nat.succ) r) var0 = r := by
  simp only [contract, sub_ren]
  have : (fun n i => betaSub (var0 (ι := ι)) (liftRen Nat.succ n) i) = Term.bvar := by
    funext n i; cases n <;> rfl
  rw [this, sub_id]

theorem contract_eta_body (x : Term ι) (c : ι → Term ι) :
    contract (.app (ren Nat.succ x) var0) c = .app x c := by
  change Term.app (contract (ren Nat.succ x) c) (fun i => betaSub c 0 i) = _
  rw [contract_ren_succ]; rfl

/-! ## Inversion lemmas -/

theorem PE.bvar_inv {n : Nat} {i : ι} {u : Term ι} (h : PE (.bvar n i) u) : u = .bvar n i := by
  cases h; rfl

theorem PE.fvar_inv {n : Nat} {i : ι} {u : Term ι} (h : PE (.fvar n i) u) : u = .fvar n i := by
  cases h; rfl

theorem PE.abs_inv {t u : Term ι} (h : PE (.abs t) u) :
    (∃ u', u = .abs u' ∧ PE t u') ∨ (∃ t₀, t = .app (ren Nat.succ t₀) var0 ∧ PE t₀ u) := by
  cases h with
  | abs h => exact .inl ⟨_, rfl, h⟩
  | eta h => exact .inr ⟨_, rfl, h⟩

theorem PE.app_inv {t : Term ι} {a : ι → Term ι} {u : Term ι} (h : PE (.app t a) u) :
    ∃ u' b, u = .app u' b ∧ PE t u' ∧ ∀ i, PE (a i) (b i) := by
  cases h with
  | app h hs => exact ⟨_, _, rfl, h, hs⟩

theorem Par.bvar_inv {n : Nat} {i : ι} {u : Term ι} (h : Par (.bvar n i) u) :
    u = .bvar n i := by
  cases h; rfl

theorem Par.fvar_inv {n : Nat} {i : ι} {u : Term ι} (h : Par (.fvar n i) u) :
    u = .fvar n i := by
  cases h; rfl

theorem Par.abs_inv {t u : Term ι} (h : Par (.abs t) u) : ∃ u', u = .abs u' ∧ Par t u' := by
  cases h with
  | abs h => exact ⟨_, rfl, h⟩

theorem par_app_inv {t : Term ι} {a : ι → Term ι} {u : Term ι} (h : Par (.app t a) u) :
    (∃ u' c, u = .app u' c ∧ Par t u' ∧ ∀ i, Par (a i) (c i)) ∨
    (∃ p q c, t = .abs p ∧ u = contract q c ∧ Par p q ∧ ∀ i, Par (a i) (c i)) := by
  cases h with
  | app h hs => exact .inl ⟨_, _, rfl, h, hs⟩
  | beta h hs => exact .inr ⟨_, _, _, rfl, rfl, h, hs⟩

theorem var0_eq_of_par {b : ι → Term ι} (h : ∀ i, Par (var0 i) (b i)) : b = var0 := by
  funext i; exact (h i).bvar_inv

theorem var0_eq_of_pe {b : ι → Term ι} (h : ∀ i, PE (var0 i) (b i)) : b = var0 := by
  funext i; exact (h i).bvar_inv

/-! ## Renaming inversion -/

theorem ren_eq_bvar {ρ : Nat → Nat} {t : Term ι} {n : Nat} {i : ι}
    (h : ren ρ t = .bvar n i) : ∃ m, t = .bvar m i ∧ ρ m = n := by
  cases t <;> simp_all [ren]

theorem ren_eq_fvar {ρ : Nat → Nat} {t : Term ι} {n : Nat} {i : ι}
    (h : ren ρ t = .fvar n i) : t = .fvar n i := by
  cases t <;> simp_all [ren]

theorem ren_eq_abs {ρ : Nat → Nat} {t s : Term ι} (h : ren ρ t = .abs s) :
    ∃ t', t = .abs t' ∧ s = ren (liftRen ρ) t' := by
  cases t <;> simp_all [ren]

theorem ren_eq_app {ρ : Nat → Nat} {t s : Term ι} {a : ι → Term ι}
    (h : ren ρ t = .app s a) :
    ∃ t' a', t = .app t' a' ∧ s = ren ρ t' ∧ a = fun i => ren ρ (a' i) := by
  cases t with
  | app t' a' =>
    simp only [ren, Term.app.injEq] at h
    exact ⟨t', a', rfl, h.1.symm, h.2.symm⟩
  | _ => simp [ren] at h

theorem ren_lift_var0 {ρ : Nat → Nat} {a : ι → Term ι}
    (h : (fun i => ren (liftRen ρ) (a i)) = var0) : a = var0 := by
  funext i
  have hi := congrFun h i
  obtain ⟨m, hm, hρ⟩ := ren_eq_bvar hi
  rw [hm]
  cases m with
  | zero => rfl
  | succ m => simp [liftRen] at hρ

theorem pe_ren_inv {ρ : Nat → Nat} {t s : Term ι} (h : PE (ren ρ t) s) :
    ∃ s', s = ren ρ s' ∧ PE t s' := by
  generalize hx : ren ρ t = x at h
  induction h generalizing t ρ with
  | bvar n i =>
    obtain ⟨m, rfl, rfl⟩ := ren_eq_bvar hx
    exact ⟨.bvar m i, rfl, .bvar m i⟩
  | fvar n i =>
    rw [ren_eq_fvar hx]
    exact ⟨.fvar n i, rfl, .fvar n i⟩
  | abs _ ih =>
    obtain ⟨t', rfl, e⟩ := ren_eq_abs hx
    obtain ⟨s', rfl, h'⟩ := ih e.symm
    exact ⟨.abs s', rfl, .abs h'⟩
  | app _ _ ih ihs =>
    obtain ⟨t', a', rfl, e1, e2⟩ := ren_eq_app hx
    obtain ⟨s', rfl, h'⟩ := ih e1.symm
    have hs : ∀ i, ∃ x, _ = ren ρ x ∧ PE (a' i) x := fun i => ihs i (congrFun e2 i).symm
    choose b' hb' using hs
    refine ⟨.app s' b', ?_, .app h' fun i => (hb' i).2⟩
    simp only [ren]
    congr 1; funext i; exact (hb' i).1
  | @eta t₀ u _ ih =>
    obtain ⟨t₁, rfl, e⟩ := ren_eq_abs hx
    obtain ⟨t₂, a₂, rfl, e1, e2⟩ := ren_eq_app e.symm
    have ha : a₂ = var0 := ren_lift_var0 e2.symm
    subst ha
    obtain ⟨t₂', rfl, e3⟩ := ren_unshift t₂ t₀ 0 ρ e1.symm
    obtain ⟨s', rfl, h'⟩ := ih e3.symm
    exact ⟨s', rfl, .eta h'⟩

theorem par_ren_inv {ρ : Nat → Nat} {t s : Term ι} (h : Par (ren ρ t) s) :
    ∃ s', s = ren ρ s' ∧ Par t s' := by
  generalize hx : ren ρ t = x at h
  induction h generalizing t ρ with
  | bvar n i =>
    obtain ⟨m, rfl, rfl⟩ := ren_eq_bvar hx
    exact ⟨.bvar m i, rfl, .bvar m i⟩
  | fvar n i =>
    rw [ren_eq_fvar hx]
    exact ⟨.fvar n i, rfl, .fvar n i⟩
  | abs _ ih =>
    obtain ⟨t', rfl, e⟩ := ren_eq_abs hx
    obtain ⟨s', rfl, h'⟩ := ih e.symm
    exact ⟨.abs s', rfl, .abs h'⟩
  | app _ _ ih ihs =>
    obtain ⟨t', a', rfl, e1, e2⟩ := ren_eq_app hx
    obtain ⟨s', rfl, h'⟩ := ih e1.symm
    have hs : ∀ i, ∃ x, _ = ren ρ x ∧ Par (a' i) x := fun i => ihs i (congrFun e2 i).symm
    choose b' hb' using hs
    refine ⟨.app s' b', ?_, .app h' fun i => (hb' i).2⟩
    simp only [ren]
    congr 1; funext i; exact (hb' i).1
  | beta _ _ ih ihs =>
    obtain ⟨t', a', rfl, e1, e2⟩ := ren_eq_app hx
    obtain ⟨p', rfl, e3⟩ := ren_eq_abs e1.symm
    obtain ⟨q', rfl, h'⟩ := ih e3.symm
    have hs : ∀ i, ∃ x, _ = ren ρ x ∧ Par (a' i) x := fun i => ihs i (congrFun e2 i).symm
    choose b' hb' using hs
    refine ⟨contract q' b', ?_, .beta h' fun i => (hb' i).2⟩
    rw [ren_contract]
    congr 1; funext i; exact (hb' i).1

theorem pe_ren_succ_cancel {t u : Term ι} (a : ι → Term ι)
    (h : PE (ren Nat.succ t) (ren Nat.succ u)) : PE t u := by
  obtain ⟨s', e, h'⟩ := pe_ren_inv h
  rwa [ren_succ_injective a e]

/-! ## Basic closure properties of `PE` -/

theorem PE.refl (t : Term ι) : PE t t := by
  induction t with
  | bvar n i => exact .bvar n i
  | fvar n i => exact .fvar n i
  | abs t ih => exact .abs ih
  | app t a iht iha => exact .app iht iha

theorem pe_ren {t u : Term ι} (h : PE t u) (ρ : Nat → Nat) : PE (ren ρ t) (ren ρ u) := by
  induction h generalizing ρ with
  | bvar n i => exact .bvar _ i
  | fvar n i => exact .fvar n i
  | abs _ ih => exact .abs (ih _)
  | app _ _ ih ihs => exact .app (ih ρ) fun i => ihs i ρ
  | @eta t u _ ih =>
    change PE (.abs (.app (BranchingLambda.ren (liftRen ρ) (BranchingLambda.ren Nat.succ t))
      (fun i => .bvar (liftRen ρ 0) i))) _
    rw [ren_lift_succ]
    exact .eta (ih ρ)

theorem pe_sub {t u : Term ι} (h : PE t u) {σ τ : Nat → ι → Term ι}
    (hσ : ∀ n i, PE (σ n i) (τ n i)) : PE (sub σ t) (sub τ u) := by
  induction h generalizing σ τ with
  | bvar n i => exact hσ n i
  | fvar n i => exact .fvar n i
  | abs _ ih =>
    refine .abs (ih fun n i => ?_)
    cases n with
    | zero => exact .bvar 0 i
    | succ n => exact pe_ren (hσ n i) Nat.succ
  | app _ _ ih ihs => exact .app (ih hσ) fun i => ihs i hσ
  | @eta t u _ ih =>
    change PE (.abs (.app (BranchingLambda.sub (liftSub σ) (BranchingLambda.ren Nat.succ t))
      (fun i => liftSub σ 0 i))) _
    rw [sub_lift_succ]
    exact .eta (ih hσ)

theorem pe_contract {t u : Term ι} {a b : ι → Term ι} (h : PE t u)
    (hab : ∀ i, PE (a i) (b i)) : PE (contract t a) (contract u b) :=
  pe_sub h fun n i => by cases n with
    | zero => exact hab i
    | succ n => exact .bvar n i

/-! ## Diamond for `PE` -/

theorem PE.diamond {t u₁ u₂ : Term ι} (h₁ : PE t u₁) (h₂ : PE t u₂) :
    ∃ w, PE u₁ w ∧ PE u₂ w := by
  induction h₁ generalizing u₂ with
  | bvar n i => exact ⟨_, .bvar n i, by rw [h₂.bvar_inv]; exact .bvar n i⟩
  | fvar n i => exact ⟨_, .fvar n i, by rw [h₂.fvar_inv]; exact .fvar n i⟩
  | @abs t v₁ h ih =>
    rcases h₂.abs_inv with ⟨u', rfl, h'⟩ | ⟨t₀, rfl, h'⟩
    · obtain ⟨w, hw₁, hw₂⟩ := ih h'
      exact ⟨.abs w, .abs hw₁, .abs hw₂⟩
    · -- `t = (↑t₀) 0`, so `v₁ = (↑x') 0` with `PE t₀ x'`
      obtain ⟨x, b, rfl, hx, hb⟩ := h.app_inv
      rw [var0_eq_of_pe hb] at ih ⊢
      obtain ⟨x', rfl, _⟩ := pe_ren_inv hx
      obtain ⟨w, hw₁, hw₂⟩ := ih (.app (pe_ren h' Nat.succ) fun i => .bvar 0 i)
      obtain ⟨y, c, rfl, hy, hc⟩ := hw₂.app_inv
      rw [var0_eq_of_pe hc] at hw₁
      obtain ⟨y', rfl, hy'⟩ := pe_ren_inv hy
      obtain ⟨z, c', e, hz, _⟩ := hw₁.app_inv
      simp only [Term.app.injEq] at e
      rw [← e.1] at hz
      exact ⟨y', .eta (pe_ren_succ_cancel var0 hz), hy'⟩
  | app _ _ ih ihs =>
    obtain ⟨u', b, rfl, h', hs⟩ := h₂.app_inv
    obtain ⟨w, hw₁, hw₂⟩ := ih h'
    have hc : ∀ i, ∃ w, PE _ w ∧ PE (b i) w := fun i => ihs i (hs i)
    choose c hc using hc
    exact ⟨.app w c, .app hw₁ fun i => (hc i).1, .app hw₂ fun i => (hc i).2⟩
  | @eta t₀ v _ ih =>
    rcases h₂.abs_inv with ⟨u', rfl, h'⟩ | ⟨t₀', e, h'⟩
    · obtain ⟨x, b, rfl, hx, hb⟩ := h'.app_inv
      rw [var0_eq_of_pe hb]
      obtain ⟨x', rfl, hx'⟩ := pe_ren_inv hx
      obtain ⟨w, hw₁, hw₂⟩ := ih hx'
      exact ⟨w, hw₁, .eta hw₂⟩
    · simp only [Term.app.injEq] at e
      rw [ren_succ_injective var0 e.1] at ih
      exact ih h'

/-! ## Subterms up to renaming, a well-founded relation -/

/-- Immediate subterm. -/
inductive Imm : Term ι → Term ι → Prop
  | abs (t : Term ι) : Imm t (.abs t)
  | appL (t : Term ι) (a : ι → Term ι) : Imm t (.app t a)
  | appR (t : Term ι) (a : ι → Term ι) (i : ι) : Imm (a i) (.app t a)

/-- `s` is an immediate subterm of `t` up to a renaming of `s`. -/
def Below (s t : Term ι) : Prop := ∃ ρ : Nat → Nat, Imm (ren ρ s) t

theorem Imm.inv_atom {z t : Term ι} (h : Imm z t) :
    (∃ t₁, t = .abs t₁ ∧ z = t₁) ∨ (∃ t₁ a, t = .app t₁ a ∧ (z = t₁ ∨ ∃ i, z = a i)) := by
  cases h with
  | abs => exact .inl ⟨_, rfl, rfl⟩
  | appL => exact .inr ⟨_, _, rfl, .inl rfl⟩
  | appR _ _ i => exact .inr ⟨_, _, rfl, .inr ⟨i, rfl⟩⟩

theorem acc_below : ∀ (t s : Term ι) (ρ : Nat → Nat), ren ρ s = t → Acc Below s := by
  intro t
  induction t with
  | bvar n i =>
    intro s ρ h
    obtain ⟨m, rfl, _⟩ := ren_eq_bvar h
    refine ⟨_, fun y ⟨σ, hy⟩ => ?_⟩
    rcases hy.inv_atom with ⟨_, e, _⟩ | ⟨_, _, e, _⟩ <;> cases e
  | fvar n i =>
    intro s ρ h
    rw [ren_eq_fvar h]
    refine ⟨_, fun y ⟨σ, hy⟩ => ?_⟩
    rcases hy.inv_atom with ⟨_, e, _⟩ | ⟨_, _, e, _⟩ <;> cases e
  | abs t₁ ih =>
    intro s ρ h
    obtain ⟨s₁, rfl, e⟩ := ren_eq_abs h
    refine ⟨_, fun y ⟨σ, hy⟩ => ?_⟩
    rcases hy.inv_atom with ⟨_, e', hz⟩ | ⟨_, _, e', _⟩
    · cases e'
      exact ih y _ (by rw [e, ← hz, ren_ren])
    · cases e'
  | app t₁ a ih iha =>
    intro s ρ h
    obtain ⟨s₁, b, rfl, e1, e2⟩ := ren_eq_app h
    refine ⟨_, fun y ⟨σ, hy⟩ => ?_⟩
    rcases hy.inv_atom with ⟨_, e', _⟩ | ⟨_, _, e', hz⟩
    · cases e'
    · cases e'
      rcases hz with hz | ⟨i, hz⟩
      · exact ih y _ (by rw [e1, ← hz, ren_ren])
      · exact iha i y _ (by rw [congrFun e2 i, ← hz, ren_ren])

theorem below_wf : WellFounded (@Below ι) := ⟨fun s => acc_below s s id (ren_id s)⟩

theorem below_abs (t : Term ι) : Below t (.abs t) := ⟨id, by rw [ren_id]; exact .abs t⟩

theorem below_appL (t : Term ι) (a : ι → Term ι) : Below t (.app t a) :=
  ⟨id, by rw [ren_id]; exact .appL t a⟩

theorem below_appR (t : Term ι) (a : ι → Term ι) (i : ι) : Below (a i) (.app t a) :=
  ⟨id, by rw [ren_id]; exact .appR t a i⟩

theorem below_ren_appL (t : Term ι) (a : ι → Term ι) : Below t (.app (ren Nat.succ t) a) :=
  ⟨Nat.succ, .appL _ a⟩

/-! ## Parallel β and parallel η commute -/

/-- A `Par`-reduct and a `PE`-reduct of `t` are joined by a `PE` step and a `Par` step. -/
def CommAt (t : Term ι) : Prop :=
  ∀ u v, Par t u → PE t v → ∃ w, PE u w ∧ Par v w

/-- The β/η overlap `(λ. p) b` where `λ. p` may be an η-redex. -/
def OverlapAt (p : Term ι) : Prop :=
  ∀ (q v₁ : Term ι) (b c wc : ι → Term ι), Par p q → PE (.abs p) v₁ →
    (∀ i, PE (c i) (wc i)) → (∀ i, Par (b i) (wc i)) →
    ∃ w, PE (contract q c) w ∧ Par (.app v₁ b) w

theorem comm_and_overlap (t : Term ι) : CommAt t ∧ OverlapAt t := by
  induction t using (WellFounded.transGen below_wf).induction with
  | _ t IH =>
  have hP : CommAt t := by
    intro u v hu hv
    cases t with
    | bvar n i =>
      exact ⟨_, by rw [hu.bvar_inv]; exact .bvar n i, by rw [hv.bvar_inv]; exact .bvar n i⟩
    | fvar n i =>
      exact ⟨_, by rw [hu.fvar_inv]; exact .fvar n i, by rw [hv.fvar_inv]; exact .fvar n i⟩
    | abs t₁ =>
      obtain ⟨u₁, rfl, hu₁⟩ := hu.abs_inv
      rcases hv.abs_inv with ⟨v₁, rfl, hv₁⟩ | ⟨t₀, rfl, hv₀⟩
      · obtain ⟨w, hw₁, hw₂⟩ := (IH t₁ (.single (below_abs t₁))).1 u₁ v₁ hu₁ hv₁
        exact ⟨.abs w, .abs hw₁, .abs hw₂⟩
      · have IH₀ := IH t₀ (.head (below_ren_appL t₀ var0) (.single (below_abs _)))
        rcases par_app_inv hu₁ with ⟨x, c, rfl, hx, hc⟩ | ⟨pp, qq, c, e, rfl, hpq, hc⟩
        · rw [var0_eq_of_par hc]
          obtain ⟨x', rfl, hx'⟩ := par_ren_inv hx
          obtain ⟨w, hw₁, hw₂⟩ := IH₀.1 x' v hx' hv₀
          exact ⟨w, .eta hw₁, hw₂⟩
        · rw [var0_eq_of_par hc]
          obtain ⟨r, rfl, rfl⟩ := ren_eq_abs e
          obtain ⟨s, rfl, hs⟩ := par_ren_inv hpq
          rw [contract_lift_succ_var0]
          exact IH₀.1 (.abs s) v (.abs hs) hv₀
    | app t₁ a =>
      obtain ⟨v₁, b, rfl, hv₁, hb⟩ := hv.app_inv
      have IHa : ∀ i, CommAt (a i) := fun i => (IH (a i) (.single (below_appR t₁ a i))).1
      rcases par_app_inv hu with ⟨u₁, c, rfl, hu₁, hc⟩ | ⟨p, q, c, rfl, rfl, hpq, hc⟩
      · obtain ⟨w, hw₁, hw₂⟩ := (IH t₁ (.single (below_appL t₁ a))).1 u₁ v₁ hu₁ hv₁
        have hwc : ∀ i, ∃ w, PE (c i) w ∧ Par (b i) w := fun i => IHa i _ _ (hc i) (hb i)
        choose wc hwc using hwc
        exact ⟨.app w wc, .app hw₁ fun i => (hwc i).1, .app hw₂ fun i => (hwc i).2⟩
      · have hwc : ∀ i, ∃ w, PE (c i) w ∧ Par (b i) w := fun i => IHa i _ _ (hc i) (hb i)
        choose wc hwc using hwc
        exact (IH p (.head (below_abs p) (.single (below_appL _ a)))).2 q v₁ b c wc hpq hv₁
          (fun i => (hwc i).1) (fun i => (hwc i).2)
  refine ⟨hP, ?_⟩
  intro q v₁ b c wc hpq hv₁ hc hb
  rcases hv₁.abs_inv with ⟨v₁', rfl, hv₁'⟩ | ⟨p₀, rfl, hv₀⟩
  · obtain ⟨w, hw₁, hw₂⟩ := hP q v₁' hpq hv₁'
    exact ⟨contract w wc, pe_contract hw₁ hc, .beta hw₂ hb⟩
  · have IH₀ := IH p₀ (.single (below_ren_appL p₀ var0))
    rcases par_app_inv hpq with ⟨x, c', rfl, hx, hc'⟩ | ⟨pp, qq, c', e, rfl, hpp, hc'⟩
    · obtain ⟨x', rfl, hx'⟩ := par_ren_inv hx
      rw [var0_eq_of_par hc', contract_eta_body]
      obtain ⟨w, hw₁, hw₂⟩ := IH₀.1 x' v₁ hx' hv₀
      exact ⟨.app w wc, .app hw₁ hc, .app hw₂ hb⟩
    · rw [var0_eq_of_par hc']
      obtain ⟨r, rfl, rfl⟩ := ren_eq_abs e
      obtain ⟨s, rfl, hs⟩ := par_ren_inv hpp
      rw [contract_lift_succ_var0]
      have IHr := IH r (.head (below_abs r) (.single (below_ren_appL _ var0)))
      exact IHr.2 s v₁ b c wc hs hv₀ hc hb

theorem par_pe_commute {t u v : Term ι} (hu : Par t u) (hv : PE t v) :
    ∃ w, PE u w ∧ Par v w :=
  (comm_and_overlap t).1 u v hu hv

/-! ## Confluence of `Par ∪ PE` -/

/-- One parallel β-step or one parallel η-step. -/
def BE (t u : Term ι) : Prop := Par t u ∨ PE t u

theorem be_diamond {t u v : Term ι} (hu : BE t u) (hv : BE t v) : ∃ w, BE u w ∧ BE v w := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · obtain ⟨w, h1, h2⟩ := par_diamond hu hv; exact ⟨w, .inl h1, .inl h2⟩
  · obtain ⟨w, h1, h2⟩ := par_pe_commute hu hv; exact ⟨w, .inr h1, .inl h2⟩
  · obtain ⟨w, h1, h2⟩ := par_pe_commute hv hu; exact ⟨w, .inl h2, .inr h1⟩
  · obtain ⟨w, h1, h2⟩ := hu.diamond hv; exact ⟨w, .inr h1, .inr h2⟩

theorem be_confluence {t u v : Term ι}
    (hu : Relation.ReflTransGen BE t u) (hv : Relation.ReflTransGen BE t v) :
    ∃ w, Relation.ReflTransGen BE u w ∧ Relation.ReflTransGen BE v w := by
  apply Relation.church_rosser _ hu hv
  intro a b c hab hac
  obtain ⟨d, hbd, hcd⟩ := be_diamond hab hac
  exact ⟨d, .single hbd, .single hcd⟩

theorem be_common_reduct {t u : Term ι} (h : Relation.EqvGen BE t u) :
    ∃ w, Relation.ReflTransGen BE t w ∧ Relation.ReflTransGen BE u w := by
  induction h with
  | rel t u h => exact ⟨u, .single h, .refl⟩
  | refl t => exact ⟨t, .refl, .refl⟩
  | symm t u h ih =>
      obtain ⟨w, htw, huw⟩ := ih
      exact ⟨w, huw, htw⟩
  | trans t u v htu huv ihtu ihuv =>
      obtain ⟨a, hta, hua⟩ := ihtu
      obtain ⟨b, hub, hvb⟩ := ihuv
      obtain ⟨w, haw, hbw⟩ := be_confluence hua hub
      exact ⟨w, hta.trans haw, hvb.trans hbw⟩

end BranchingLambda

end SPEta
