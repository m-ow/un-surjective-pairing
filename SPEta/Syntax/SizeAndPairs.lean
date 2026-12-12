import SPEta.Syntax.Basic

/-!
# Syntactic helpers for λβηSP (size, closing, pairs)

λβηSP (`SPEta.Statement`) is the locally nameless λ-calculus with `D`, `F`, `S` and the rules β, η,
`F (D a b) → a`, `S (D a b) → b`, `D (F t) (S t) → t`. This module provides the size `sz`
(abstraction costs two) with `sz_openRec_fvar`, and `closeRec_notMem`, `IsPair`,
`normal_proj_of_nonPair`.
-/

namespace SPEta

open PreTerm (openRec fv closeRec)

set_option autoImplicit false

/-- Size used for the induction: abstraction costs two, everything else adds up. -/
def PreTerm.sz : PreTerm → ℕ
  | .abs t   => sz t + 2
  | .app t u => sz t + sz u
  | _        => 1

open PreTerm (sz)

lemma sz_pos : ∀ t : PreTerm, 1 ≤ sz t
  | .abs t   => by have := sz_pos t; simp [sz]
  | .app t u => by have := sz_pos t; have := sz_pos u; simp [sz]; omega
  | .bvar _ | .fvar _ | .D | .F | .S => le_refl 1

lemma sz_openRec_fvar (x : ℕ) : ∀ (t : PreTerm) (k : ℕ), sz (openRec k (.fvar x) t) = sz t
  | .bvar i, k => by by_cases h : i = k <;> simp [openRec, sz, h]
  | .fvar _, _ | .D, _ | .F, _ | .S, _ => rfl
  | .abs t, k => by simp [openRec, sz, sz_openRec_fvar x t (k + 1)]
  | .app t u, k => by simp [openRec, sz, sz_openRec_fvar x t k, sz_openRec_fvar x u k]

lemma closeRec_notMem (x : ℕ) : ∀ (t : PreTerm) (k : ℕ), x ∉ fv t → closeRec k x t = t
  | .bvar _, _, _ | .D, _, _ | .F, _, _ | .S, _, _ => rfl
  | .fvar y, _, hx => by
    simp only [fv, Finset.mem_singleton] at hx
    simp [closeRec, Ne.symm hx]
  | .abs t, k, hx => by simp only [fv] at hx; simp [closeRec, closeRec_notMem x t (k + 1) hx]
  | .app t u, k, hx => by
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [closeRec, closeRec_notMem x t k hx.1, closeRec_notMem x u k hx.2]

/-- A pre-term is a pair `D a b`. -/
def IsPair (t : PreTerm) : Prop := ∃ a b, t = .app (.app .D a) b

lemma normal_proj_of_nonPair {u : PreTerm} (hnu : NF u) (hnp : ¬ IsPair u) (P : PreTerm)
    (hP : P = .F ∨ P = .S) : NF (.app P u) := by
  rintro ⟨r, hr⟩
  rcases hP with rfl | rfl
  · cases hr with
    | fst _ _ => exact hnp ⟨_, _, rfl⟩
    | appL h _ => cases h
    | appR _ h => exact hnu ⟨_, h⟩
  · cases hr with
    | snd _ _ => exact hnp ⟨_, _, rfl⟩
    | appL h _ => cases h
    | appR _ h => exact hnu ⟨_, h⟩

end SPEta
