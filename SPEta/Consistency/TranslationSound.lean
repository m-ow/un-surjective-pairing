import SPEta.Consistency.Translation

/-!
# The interleaving translation is sound for λβηSP

The translation `translate` of `SPEta.Consistency.Translation` (each source variable becomes an
`ℕ`-indexed group, pairs interleave even and odd coordinates) sends every βηSP-step to a finite
chain of family-wide parallel β- or η-steps (`red_translate`, `conv_translate`). With confluence of
`BE = Par ∪ PE` (`be_common_reduct`, `SPEta.Generic.BranchingLambda.ParallelEta`) this separates
terms whose translations are distinct and inert (`Inert.eq_of_eqvGen`), for instance two distinct
free variables (`inert_fvar`).
-/

namespace SPEta

open PreTerm (openRec fv)

set_option autoImplicit false

open BranchingLambda

namespace SurjectivePairing

theorem pe_freeSub {t u : Term Nat} (h : PE t u) {τ υ : Nat → Nat → Term Nat}
    (hτ : ∀ n i, PE (τ n i) (υ n i)) : PE (freeSub τ t) (freeSub υ u) := by
  induction h generalizing τ υ with
  | bvar n i => exact .bvar n i
  | fvar n i => exact hτ n i
  | abs _ ih => exact .abs (ih fun n i => pe_ren (hτ n i) Nat.succ)
  | app _ _ ih ihs => exact .app (ih hτ) fun i => ihs i hτ
  | @eta t u _ ih =>
    change PE (.abs (.app (freeSub (liftFreeSub τ) (ren Nat.succ t))
      (fun i => freeSub (liftFreeSub τ) (var0 i)))) _
    have e : freeSub (liftFreeSub τ) (ren Nat.succ t) = ren Nat.succ (freeSub τ t) :=
      (ren_freeSub Nat.succ τ t).symm
    rw [e]
    exact .eta (ih hτ)

theorem FamConvE.abs {a b : Nat → Term Nat} (h : FamConvE a b) :
    FamConvE (fun n => .abs (a n)) (fun n => .abs (b n)) :=
  h.map (fun a n => .abs (a n)) fun hab => hab.elim (fun h => .inl fun n => .abs (h n))
    (fun h => .inr fun n => .abs (h n))

theorem FamConvE.app_left {a b : Nat → Term Nat} (h : FamConvE a b) (c : Nat → Term Nat) :
    FamConvE (fun n => .app (a n) c) (fun n => .app (b n) c) :=
  h.map (fun a n => .app (a n) c) fun hab => hab.elim
    (fun h => .inl fun n => .app (h n) fun i => .refl (c i))
    (fun h => .inr fun n => .app (h n) fun i => PE.refl (c i))

theorem FamConvE.freeSub {a b : Nat → Term Nat} (h : FamConvE a b)
    (τ : Nat → Nat → Term Nat) :
    FamConvE (fun n => BranchingLambda.freeSub τ (a n))
      (fun n => BranchingLambda.freeSub τ (b n)) :=
  h.map (fun a n => BranchingLambda.freeSub τ (a n)) fun hab => hab.elim
    (fun h => .inl fun n => (h n).freeSub fun y i => .refl (τ y i))
    (fun h => .inr fun n => pe_freeSub (h n) fun y i => PE.refl (τ y i))

theorem FamConvE.coord {a b : Nat → Term Nat} (h : FamConvE a b) (n : Nat) :
    Relation.EqvGen BE (a n) (b n) := by
  induction h with
  | rel a b h => exact .rel _ _ (h.elim (fun h => .inl (h n)) (fun h => .inr (h n)))
  | refl a => exact .refl _
  | symm a b h ih => exact .symm _ _ ih
  | trans a b c hab hbc ihab ihbc => exact .trans _ _ _ ihab ihbc

theorem red_translate {t u : PreTerm} (h : Red t u) :
    FamConvE (translate t) (translate u) := by
  induction h with
  | @beta t u ht hu =>
      refine .rel _ _ (.inl ?_)
      intro n
      change Par (.app (.abs (translate t n)) (translate u)) (translate (t ^ u) n)
      rw [← contract_translate (scoped_of_lc ht) (scoped_of_lc hu) n]
      exact .beta (.refl _) (fun i => .refl (translate u i))
  | @fst t u => exact fst_pair_famConv (translate t) (translate u)
  | @snd t u => exact snd_pair_famConv (translate t) (translate u)
  | @sp t => exact surjective_pair_famConv (translate t)
  | @eta t ht =>
      refine .rel _ _ (.inr ?_)
      intro n
      change PE (.abs (.app (translate t n) var0)) (translate t n)
      conv => lhs; rw [← ren_translate_closed (scoped_of_lc ht) Nat.succ n]
      exact .eta (PE.refl _)
  | abs L t u _ ih =>
      fresh x ∉ L ∪ (fv t ∪ fv u) with ⟨hx1, hx2, hx3⟩
      have ho : FamConvE
          (fun n => freeSub (closingSub 0 x) (translate (openRec 0 (.fvar x) t) n))
          (fun n => freeSub (closingSub 0 x) (translate (openRec 0 (.fvar x) u) n)) :=
        (ih x hx1).freeSub (closingSub 0 x)
      simp only [freeSub_translate_openRec hx2, freeSub_translate_openRec hx3] at ho
      exact ho.abs
  | @appL t t' u _ _ ih => exact ih.app_left (translate u)
  | @appR t u u' _ _ ih => exact ih.app_right (translate t)

theorem conv_translate {t u : PreTerm} (h : Conv t u) (n : Nat) :
    Relation.EqvGen BE (translate t n) (translate u n) := by
  have : FamConvE (translate t) (translate u) := by
    induction h with
    | red h => exact red_translate h
    | refl t => exact .refl _
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  exact this.coord n

/-! ## Inert terms and consistency -/

/-- A term with no `Par`- or `PE`-step other than to itself. -/
def Inert (t : Term Nat) : Prop := ∀ s, BE t s → s = t

theorem Inert.reds {t s : Term Nat} (ht : Inert t) (h : Relation.ReflTransGen BE t s) : s = t := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; exact ht _ hstep

theorem Inert.eq_of_eqvGen {t s : Term Nat} (ht : Inert t) (hs : Inert s)
    (h : Relation.EqvGen BE t s) : t = s := by
  obtain ⟨w, htw, hsw⟩ := be_common_reduct h
  rw [← ht.reds htw, hs.reds hsw]

theorem inert_fvar (x n : Nat) : Inert (.fvar x n) := by
  rintro s (h | h)
  · exact h.fvar_inv
  · exact h.fvar_inv

end SurjectivePairing

end SPEta
