import SPEta.Syntax.Basic
import SPEta.Generic.BranchingLambda.ParallelEta

/-!
# The interleaving translation of λβηSP into `BranchingLambda.Term`

`translate` sends each pre-term of `SPEta.Statement` (locally nameless, `D`, `F`, `S`) to an
`ℕ`-indexed family of terms of `BranchingLambda.Term ℕ`: each source variable becomes a countable
group, and pairs interleave even and odd coordinates. Two uniform parallel β-steps compute a pair
(`pair_famConv`), and the rules `F (D a b) → a`, `S (D a b) → b`, `D (F t) (S t) → t` hold up to
`FamConvE` (`fst_pair_famConv`, `snd_pair_famConv`, `surjective_pair_famConv`).
-/

namespace SPEta

open PreTerm (openRec lc fv)

set_option autoImplicit false

namespace SurjectivePairing

/-- All bound indices are below the number of surrounding binders. -/
def Scoped (k : Nat) : PreTerm → Prop
  | .bvar i => i < k
  | .fvar _ => True
  | .abs t => Scoped (k + 1) t
  | .app t u => Scoped k t ∧ Scoped k u
  | .D | .F | .S => True

theorem scoped_of_openRec {t s : PreTerm} {k : Nat}
    (h : Scoped k (openRec k s t)) : Scoped (k + 1) t := by
  induction t generalizing k with
  | bvar i =>
      change i < k + 1
      by_cases hi : i = k
      · omega
      · have hi' : i < k := by simpa [openRec, hi, Scoped] using h
        omega
  | fvar x => trivial
  | abs t ih => exact ih h
  | app t u iht ihu => exact ⟨iht h.1, ihu h.2⟩
  | D | F | S => trivial

theorem scoped_of_lc {t : PreTerm} (h : lc t) : Scoped 0 t := by
  induction h with
  | fvar x => trivial
  | D | F | S => trivial
  | abs L t body ih =>
      obtain ⟨x, hx⟩ := exists_notMem_finset L
      exact scoped_of_openRec (ih x hx)
  | app ht hu iht ihu => exact ⟨iht, ihu⟩

open BranchingLambda

/-- Each source variable becomes a countable group; pairing interleaves coordinates. -/
def translate : PreTerm → Nat → Term Nat
  | .bvar d, n => .bvar d n
  | .fvar x, n => .fvar x n
  | .abs t, n => .abs (translate t n)
  | .app t u, n => .app (translate t n) (translate u)
  | .D, n => .abs (.abs (if n % 2 = 0 then .bvar 1 (n / 2) else .bvar 0 (n / 2)))
  | .F, n => .abs (.bvar 0 (2 * n))
  | .S, n => .abs (.bvar 0 (2 * n + 1))

theorem ren_translate_of_scoped {t : PreTerm} {k : Nat} (ht : Scoped k t)
    (ρ : Nat → Nat) (hρ : ∀ d, d < k → ρ d = d) (n : Nat) :
    ren ρ (translate t n) = translate t n := by
  induction t generalizing k ρ n with
  | bvar d => simp only [translate, ren, hρ d ht]
  | fvar x => rfl
  | abs t ih =>
      apply congrArg Term.abs
      apply ih ht
      intro d hd
      cases d with
      | zero => rfl
      | succ d =>
          have hd' : d < k := by omega
          simp only [liftRen, hρ d hd']
  | app t u iht ihu =>
      apply congrArg₂ Term.app
      · exact iht ht.1 ρ hρ n
      · funext i
        exact ihu ht.2 ρ hρ i
  | D =>
      by_cases hn : n % 2 = 0 <;> simp [translate, hn, ren, liftRen]
  | F => rfl
  | S => rfl

theorem ren_translate_closed {t : PreTerm} (ht : Scoped 0 t)
    (ρ : Nat → Nat) (n : Nat) : ren ρ (translate t n) = translate t n :=
  ren_translate_of_scoped ht ρ (fun d hd => (Nat.not_lt_zero d hd).elim) n

theorem sub_translate_openRec {t u : PreTerm} {k : Nat}
    {σ : Nat → Nat → Term Nat} (ht : Scoped (k + 1) t) (hu : Scoped 0 u)
    (hσ : ∀ d i, d < k → σ d i = .bvar d i)
    (hk : ∀ i, σ k i = translate u i) (n : Nat) :
    sub σ (translate t n) = translate (openRec k u t) n := by
  induction t generalizing k σ n with
  | bvar d =>
      by_cases hd : d = k
      · subst d
        simp [translate, sub, hk, openRec]
      · have hd' : d < k := by change d < k + 1 at ht; omega
        simp only [translate, sub, hσ d n hd', openRec, ite_eq_right hd]
  | fvar x => rfl
  | abs t ih =>
      apply congrArg Term.abs
      apply ih ht
      · intro d i hd
        cases d with
        | zero => rfl
        | succ d =>
            have hd' : d < k := by omega
            simp only [liftSub, hσ d i hd', ren]
      · intro i
        change ren Nat.succ (σ k i) = translate u i
        rw [hk]
        exact ren_translate_closed hu Nat.succ i
  | app t v iht ihv =>
      apply congrArg₂ Term.app
      · exact iht ht.1 hσ hk n
      · funext i
        exact ihv ht.2 hσ hk i
  | D =>
      by_cases hn : n % 2 = 0 <;>
        simp [translate, openRec, hn, sub, liftSub, ren]
  | F => rfl
  | S => rfl

theorem contract_translate {t u : PreTerm} (ht : Scoped 1 t) (hu : Scoped 0 u)
    (n : Nat) : contract (translate t n) (translate u) = translate (t ^ u) n := by
  apply sub_translate_openRec ht hu
  · intro d i hd
    exact (Nat.not_lt_zero d hd).elim
  · intro i
    rfl

/-- Close one free group at the current binder depth, leaving all other groups alone. -/
def closingSub (k x : Nat) (y i : Nat) : Term Nat :=
  if y = x then .bvar k i else .fvar y i

theorem liftFreeSub_closingSub (k x : Nat) :
    liftFreeSub (closingSub k x) = closingSub (k + 1) x := by
  funext y i
  by_cases hy : y = x <;> simp [liftFreeSub, closingSub, hy, ren]

theorem freeSub_translate_openRec {t : PreTerm} {x : Nat} (hx : x ∉ fv t) (k n : Nat) :
    freeSub (closingSub k x) (translate (openRec k (.fvar x) t) n) = translate t n := by
  induction t generalizing k n with
  | bvar d =>
      by_cases hd : d = k <;>
        simp [openRec, hd, translate, freeSub, closingSub]
  | fvar y =>
      have hy : y ≠ x := by simpa [fv, eq_comm] using hx
      simp only [openRec, translate, freeSub, closingSub, ite_eq_right hy]
  | abs t ih =>
      simpa only [openRec, translate, freeSub, liftFreeSub_closingSub] using
        congrArg Term.abs (ih hx (k + 1) n)
  | app t u iht ihu =>
      simp only [fv, Finset.mem_union, not_or] at hx
      apply congrArg₂ Term.app
      · exact iht hx.1 k n
      · funext i
        exact ihu hx.2 k i
  | D =>
      by_cases hn : n % 2 = 0 <;> simp [openRec, translate, hn, freeSub]
  | F => rfl
  | S => rfl

/-- One family-wide parallel β-step or one family-wide parallel η-step. -/
def FamBE (a b : Nat → Term Nat) : Prop := (∀ n, Par (a n) (b n)) ∨ (∀ n, PE (a n) (b n))

/-- Finite paths of family steps, not merely pointwise finite paths. -/
abbrev FamConvE : (Nat → Term Nat) → (Nat → Term Nat) → Prop := Relation.EqvGen FamBE

theorem FamConvE.map (f : (Nat → Term Nat) → (Nat → Term Nat))
    (hf : ∀ {a b}, FamBE a b → FamBE (f a) (f b))
    {a b : Nat → Term Nat} (h : FamConvE a b) : FamConvE (f a) (f b) := by
  induction h with
  | rel a b h => exact .rel _ _ (hf h)
  | refl a => exact .refl _
  | symm a b h ih => exact .symm _ _ ih
  | trans a b c hab hbc ihab ihbc => exact .trans _ _ _ ihab ihbc

theorem FamConvE.app_right {b c : Nat → Term Nat} (h : FamConvE b c) (a : Nat → Term Nat) :
    FamConvE (fun n => .app (a n) b) (fun n => .app (a n) c) :=
  h.map (fun b n => .app (a n) b) fun hbc => hbc.elim
    (fun h => .inl fun n => .app (.refl (a n)) h)
    (fun h => .inr fun n => .app (PE.refl (a n)) h)

/-- Two uniform parallel steps compute a pair, even for arbitrary raw arguments. -/
theorem pair_famConv (a b : Nat → Term Nat) :
    FamConvE (fun n => .app (.app (translate .D n) a) b)
      (fun n => if n % 2 = 0 then a (n / 2) else b (n / 2)) := by
  let c : Nat → Term Nat := fun n =>
    .app (.abs (if n % 2 = 0 then ren Nat.succ (a (n / 2)) else .bvar 0 (n / 2))) b
  refine .trans _ c _ (.rel _ _ (.inl ?_)) (.rel _ _ (.inl ?_))
  · intro n
    apply Par.app ?_ (fun i => .refl (b i))
    by_cases hn : n % 2 = 0
    · simp only [translate, ite_eq_left hn]
      exact .beta (.refl _) (fun i => .refl (a i))
    · simp only [translate, ite_eq_right hn]
      exact .beta (.refl _) (fun i => .refl (a i))
  · intro n
    change Par
      (.app (.abs (if n % 2 = 0 then ren Nat.succ (a (n / 2)) else .bvar 0 (n / 2))) b)
      (if n % 2 = 0 then a (n / 2) else b (n / 2))
    by_cases hn : n % 2 = 0
    · simp only [ite_eq_left hn]
      simpa only [contract_ren_succ] using
        (Par.beta (a := b) (b := b) (.refl (ren Nat.succ (a (n / 2))))
          (fun i => .refl (b i)))
    · simp only [ite_eq_right hn]
      exact .beta (.refl _) (fun i => .refl (b i))

theorem fst_pair_famConv (a b : Nat → Term Nat) :
    FamConvE (fun n => .app (translate .F n)
      (fun i => .app (.app (translate .D i) a) b)) a := by
  refine .trans _ _ _ ((pair_famConv a b).app_right (translate .F)) (.rel _ _ (.inl ?_))
  intro n
  have hm : (2 * n) % 2 = 0 := by omega
  have hd : (2 * n) / 2 = n := by omega
  have hβ : Par
      (.app (translate .F n) (fun i => if i % 2 = 0 then a (i / 2) else b (i / 2)))
      (if (2 * n) % 2 = 0 then a ((2 * n) / 2) else b ((2 * n) / 2)) :=
    .beta (.refl _) (fun i => .refl _)
  simpa only [ite_eq_left hm, hd] using hβ

theorem snd_pair_famConv (a b : Nat → Term Nat) :
    FamConvE (fun n => .app (translate .S n)
      (fun i => .app (.app (translate .D i) a) b)) b := by
  refine .trans _ _ _ ((pair_famConv a b).app_right (translate .S)) (.rel _ _ (.inl ?_))
  intro n
  have hm : (2 * n + 1) % 2 ≠ 0 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  have hβ : Par
      (.app (translate .S n) (fun i => if i % 2 = 0 then a (i / 2) else b (i / 2)))
      (if (2 * n + 1) % 2 = 0 then a ((2 * n + 1) / 2) else b ((2 * n + 1) / 2)) :=
    .beta (.refl _) (fun i => .refl _)
  simpa only [ite_eq_right hm, hd] using hβ

theorem surjective_pair_famConv (a : Nat → Term Nat) :
    FamConvE (fun n => .app
      (.app (translate .D n) (fun i => .app (translate .F i) a))
      (fun i => .app (translate .S i) a)) a := by
  refine .trans _ _ _
    (pair_famConv (fun i => .app (translate .F i) a)
      (fun i => .app (translate .S i) a)) (.rel _ _ (.inl ?_))
  intro n
  change Par
    (if n % 2 = 0 then .app (translate .F (n / 2)) a
      else .app (translate .S (n / 2)) a) (a n)
  by_cases hn : n % 2 = 0
  · have hd : 2 * (n / 2) = n := by omega
    simp only [ite_eq_left hn, translate, hd]
    exact .beta (.refl _) (fun i => .refl (a i))
  · have hd : 2 * (n / 2) + 1 = n := by omega
    simp only [ite_eq_right hn, translate, hd]
    exact .beta (.refl _) (fun i => .refl (a i))

end SurjectivePairing

end SPEta
