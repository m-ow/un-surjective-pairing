import Mathlib.Logic.Relation

/-!
# λ-terms with `ι`-indexed argument families: parallel β and its diamond

`Term ι`: λ-terms in de Bruijn form whose variables carry an index `i : ι` and whose applications
take a family `ι → Term ι` of arguments. `Par`: parallel β-reduction.

## Main results

* `Par.triangle`, `par_diamond`: every `Par`-reduct of `t` reduces to `develop t`, so `Par` has the
  diamond property.
* `Par.sub`, `Par.contract`, `Par.freeSub`: `Par` is compatible with substitution.
-/

namespace SPEta
set_option autoImplicit false

namespace BranchingLambda

inductive Term (ι : Type) : Type
  | bvar : Nat → ι → Term ι
  | fvar : Nat → ι → Term ι
  | abs : Term ι → Term ι
  | app : Term ι → (ι → Term ι) → Term ι

variable {ι : Type}

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

def ren (ρ : Nat → Nat) : Term ι → Term ι
  | .bvar n i => .bvar (ρ n) i
  | .fvar n i => .fvar n i
  | .abs t => .abs (ren (liftRen ρ) t)
  | .app t a => .app (ren ρ t) (fun i => ren ρ (a i))

def liftSub (σ : Nat → ι → Term ι) : Nat → ι → Term ι
  | 0, i => .bvar 0 i
  | n + 1, i => ren Nat.succ (σ n i)

def sub (σ : Nat → ι → Term ι) : Term ι → Term ι
  | .bvar n i => σ n i
  | .fvar n i => .fvar n i
  | .abs t => .abs (sub (liftSub σ) t)
  | .app t a => .app (sub σ t) (fun i => sub σ (a i))

def betaSub (a : ι → Term ι) : Nat → ι → Term ι
  | 0, i => a i
  | n + 1, i => .bvar n i

def contract (t : Term ι) (a : ι → Term ι) : Term ι := sub (betaSub a) t

@[simp] theorem liftRen_id : liftRen id = id := by
  funext n
  cases n <;> rfl

theorem liftRen_comp (ρ τ : Nat → Nat) :
    (fun n => liftRen ρ (liftRen τ n)) = liftRen (fun n => ρ (τ n)) := by
  funext n
  cases n <;> rfl

@[simp] theorem ren_id (t : Term ι) : ren id t = t := by
  induction t with
  | bvar n i => rfl
  | fvar n i => rfl
  | abs t ih => simpa [ren] using congrArg Term.abs ih
  | app t a iht iha => simp only [ren, iht, iha]

theorem ren_ren (ρ τ : Nat → Nat) (t : Term ι) :
    ren ρ (ren τ t) = ren (fun n => ρ (τ n)) t := by
  induction t generalizing ρ τ with
  | bvar n i => rfl
  | fvar n i => rfl
  | abs t ih => simp only [ren, ih, liftRen_comp]
  | app t a iht iha => simp only [ren, iht, iha]

theorem ren_lift_succ (ρ : Nat → Nat) (t : Term ι) :
    ren (liftRen ρ) (ren Nat.succ t) = ren Nat.succ (ren ρ t) := by
  rw [ren_ren, ren_ren]
  rfl

@[simp] theorem liftSub_bvar : liftSub (@Term.bvar ι) = Term.bvar := by
  funext n i
  cases n <;> rfl

@[simp] theorem sub_id (t : Term ι) : sub Term.bvar t = t := by
  induction t with
  | bvar n i => rfl
  | fvar n i => rfl
  | abs t ih => simpa [sub] using congrArg Term.abs ih
  | app t a iht iha => simp only [sub, iht, iha]

theorem sub_ren (σ : Nat → ι → Term ι) (ρ : Nat → Nat) (t : Term ι) :
    sub σ (ren ρ t) = sub (fun n i => σ (ρ n) i) t := by
  induction t generalizing σ ρ with
  | bvar n i => rfl
  | fvar n i => rfl
  | abs t ih =>
      simp only [ren, sub, ih]
      congr 2
      funext n i
      cases n <;> rfl
  | app t a iht iha => simp only [ren, sub, iht, iha]

theorem ren_sub (ρ : Nat → Nat) (σ : Nat → ι → Term ι) (t : Term ι) :
    ren ρ (sub σ t) = sub (fun n i => ren ρ (σ n i)) t := by
  induction t generalizing ρ σ with
  | bvar n i => rfl
  | fvar n i => rfl
  | abs t ih =>
      simp only [ren, sub, ih]
      congr 2
      funext n i
      cases n with
      | zero => rfl
      | succ n => exact ren_lift_succ ρ (σ n i)
  | app t a iht iha => simp only [ren, sub, iht, iha]

theorem sub_lift_succ (σ : Nat → ι → Term ι) (t : Term ι) :
    sub (liftSub σ) (ren Nat.succ t) = ren Nat.succ (sub σ t) := by
  rw [sub_ren, ren_sub]
  rfl

theorem sub_sub (σ τ : Nat → ι → Term ι) (t : Term ι) :
    sub σ (sub τ t) = sub (fun n i => sub σ (τ n i)) t := by
  induction t generalizing σ τ with
  | bvar n i => rfl
  | fvar n i => rfl
  | abs t ih =>
      simp only [sub, ih]
      congr 2
      funext n i
      cases n with
      | zero => rfl
      | succ n => exact sub_lift_succ σ (τ n i)
  | app t a iht iha => simp only [sub, iht, iha]

theorem contract_ren_succ (t : Term ι) (a : ι → Term ι) :
    contract (ren Nat.succ t) a = t := by
  simpa only [contract, sub_ren, betaSub] using sub_id t

theorem ren_contract (ρ : Nat → Nat) (t : Term ι) (a : ι → Term ι) :
    ren ρ (contract t a) =
      contract (ren (liftRen ρ) t) (fun i => ren ρ (a i)) := by
  simp only [contract, ren_sub, sub_ren]
  congr 1
  funext n i
  cases n <;> rfl

theorem sub_contract (σ : Nat → ι → Term ι) (t : Term ι) (a : ι → Term ι) :
    sub σ (contract t a) =
      contract (sub (liftSub σ) t) (fun i => sub σ (a i)) := by
  simp only [contract, sub_sub]
  congr 1
  funext n i
  cases n with
  | zero => rfl
  | succ n =>
      change σ n i = contract (ren Nat.succ (σ n i)) (fun j => sub σ (a j))
      exact (contract_ren_succ (σ n i) _).symm

inductive Par : Term ι → Term ι → Prop
  | bvar (n : Nat) (i : ι) : Par (.bvar n i) (.bvar n i)
  | fvar (n : Nat) (i : ι) : Par (.fvar n i) (.fvar n i)
  | abs {t u : Term ι} : Par t u → Par (.abs t) (.abs u)
  | app {t u : Term ι} {a b : ι → Term ι} :
      Par t u → (∀ i, Par (a i) (b i)) → Par (.app t a) (.app u b)
  | beta {t u : Term ι} {a b : ι → Term ι} :
      Par t u → (∀ i, Par (a i) (b i)) → Par (.app (.abs t) a) (contract u b)

theorem Par.refl (t : Term ι) : Par t t := by
  induction t with
  | bvar n i => exact .bvar n i
  | fvar n i => exact .fvar n i
  | abs t ih => exact .abs ih
  | app t a iht iha => exact .app iht iha

theorem Par.ren {t u : Term ι} (h : Par t u) (ρ : Nat → Nat) :
    Par (ren ρ t) (ren ρ u) := by
  induction h generalizing ρ with
  | bvar n i => exact .bvar (ρ n) i
  | fvar n i => exact .fvar n i
  | abs h ih => exact .abs (ih (liftRen ρ))
  | app ht ha iht iha => exact .app (iht ρ) (fun i => iha i ρ)
  | beta ht ha iht iha =>
      simpa only [BranchingLambda.ren, ren_contract] using
        Par.beta (iht (liftRen ρ)) (fun i => iha i ρ)

theorem Par.liftSub {σ τ : Nat → ι → Term ι} (h : ∀ n i, Par (σ n i) (τ n i)) :
    ∀ n i, Par (liftSub σ n i) (liftSub τ n i) := by
  intro n i
  cases n with
  | zero => exact .bvar 0 i
  | succ n => exact (h n i).ren Nat.succ

theorem Par.sub {t u : Term ι} (h : Par t u) {σ τ : Nat → ι → Term ι}
    (hστ : ∀ n i, Par (σ n i) (τ n i)) : Par (sub σ t) (sub τ u) := by
  induction h generalizing σ τ with
  | bvar n i => exact hστ n i
  | fvar n i => exact .fvar n i
  | abs h ih => exact .abs (ih (Par.liftSub hστ))
  | app ht ha iht iha => exact .app (iht hστ) (fun i => iha i hστ)
  | beta ht ha iht iha =>
      simpa only [BranchingLambda.sub, sub_contract] using
        Par.beta (iht (Par.liftSub hστ)) (fun i => iha i hστ)

theorem Par.contract {t u : Term ι} {a b : ι → Term ι}
    (h : Par t u) (ha : ∀ i, Par (a i) (b i)) : Par (contract t a) (contract u b) := by
  apply h.sub
  intro n i
  cases n with
  | zero => exact ha i
  | succ n => exact .bvar n i

/-- Develops all redexes of the input simultaneously, even at infinite arity. -/
def develop : Term ι → Term ι
  | .bvar n i => .bvar n i
  | .fvar n i => .fvar n i
  | .abs t => .abs (develop t)
  | .app (.abs t) a => contract (develop t) (fun i => develop (a i))
  | .app t a => .app (develop t) (fun i => develop (a i))

theorem Par.triangle {t u : Term ι} (h : Par t u) : Par u (develop t) := by
  induction h with
  | bvar n i => exact .bvar n i
  | fvar n i => exact .fvar n i
  | abs h ih => exact .abs ih
  | @app t u a b ht ha iht iha =>
      cases t with
      | bvar n i => exact .app iht iha
      | fvar n i => exact .app iht iha
      | abs t =>
          cases ht with
          | abs ht =>
              cases iht with
              | abs iht => exact .beta iht iha
      | app t c => exact .app iht iha
  | beta ht ha iht iha => exact iht.contract iha

theorem par_diamond {t u v : Term ι} (hu : Par t u) (hv : Par t v) :
    ∃ w, Par u w ∧ Par v w :=
  ⟨develop t, hu.triangle, hv.triangle⟩

def liftFreeSub (τ : Nat → ι → Term ι) (n : Nat) (i : ι) : Term ι :=
  ren Nat.succ (τ n i)

/-- Substitution for free variables. The images may contain bound variables, so they are shifted
under `abs`. -/
def freeSub (τ : Nat → ι → Term ι) : Term ι → Term ι
  | .bvar n i => .bvar n i
  | .fvar n i => τ n i
  | .abs t => .abs (freeSub (liftFreeSub τ) t)
  | .app t a => .app (freeSub τ t) (fun i => freeSub τ (a i))

theorem ren_freeSub (ρ : Nat → Nat) (τ : Nat → ι → Term ι) (t : Term ι) :
    ren ρ (freeSub τ t) = freeSub (fun n i => ren ρ (τ n i)) (ren ρ t) := by
  induction t generalizing ρ τ with
  | bvar n i => rfl
  | fvar n i => rfl
  | abs t ih =>
      simp only [ren, freeSub, ih]
      congr 2
      funext n i
      exact ren_lift_succ ρ (τ n i)
  | app t a iht iha => simp only [ren, freeSub, iht, iha]

/-- A commuting substitution square, with separate conditions for bound and free images. -/
theorem freeSub_sub_comm (σ δ τ υ : Nat → ι → Term ι)
    (hb : ∀ n i, freeSub τ (σ n i) = δ n i)
    (hf : ∀ n i, τ n i = sub δ (υ n i)) (t : Term ι) :
    freeSub τ (sub σ t) = sub δ (freeSub υ t) := by
  induction t generalizing σ δ τ υ with
  | bvar n i => exact hb n i
  | fvar n i => exact hf n i
  | abs t ih =>
      apply congrArg Term.abs
      apply ih
      · intro n i
        cases n with
        | zero => rfl
        | succ n =>
            change freeSub (fun k j => ren Nat.succ (τ k j)) (ren Nat.succ (σ n i)) =
              ren Nat.succ (δ n i)
            rw [← ren_freeSub, hb]
      · intro n i
        change ren Nat.succ (τ n i) = sub (liftSub δ) (ren Nat.succ (υ n i))
        rw [hf, sub_lift_succ]
  | app t a iht iha =>
      apply congrArg₂ Term.app
      · apply iht <;> assumption
      · funext i
        apply iha <;> assumption

theorem freeSub_contract (τ : Nat → ι → Term ι) (t : Term ι) (a : ι → Term ι) :
    freeSub τ (contract t a) =
      contract (freeSub (liftFreeSub τ) t) (fun i => freeSub τ (a i)) := by
  apply freeSub_sub_comm
  · intro n i
    cases n <;> rfl
  · intro n i
    exact (contract_ren_succ (τ n i) (fun j => freeSub τ (a j))).symm

theorem Par.liftFreeSub {τ υ : Nat → ι → Term ι}
    (h : ∀ n i, Par (τ n i) (υ n i)) :
    ∀ n i, Par (liftFreeSub τ n i) (liftFreeSub υ n i) := by
  intro n i
  exact (h n i).ren Nat.succ

theorem Par.freeSub {t u : Term ι} (h : Par t u) {τ υ : Nat → ι → Term ι}
    (hτυ : ∀ n i, Par (τ n i) (υ n i)) : Par (freeSub τ t) (freeSub υ u) := by
  induction h generalizing τ υ with
  | bvar n i => exact .bvar n i
  | fvar n i => exact hτυ n i
  | abs h ih => exact .abs (ih (Par.liftFreeSub hτυ))
  | app ht ha iht iha => exact .app (iht hτυ) (fun i => iha i hτυ)
  | beta ht ha iht iha =>
      simpa only [BranchingLambda.freeSub, freeSub_contract] using
        Par.beta (iht (Par.liftFreeSub hτυ)) (fun i => iha i hτυ)

end BranchingLambda

end SPEta
