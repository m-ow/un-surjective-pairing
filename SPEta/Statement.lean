import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# λβηSP and unique normal forms

The definitions of λβηSP in locally nameless representation: pre-terms with the pairing constants
`D`, `F`, `S`, one-step reduction `Red` (β, the three pairing rules, η, and their compatible
closure), conversion `Conv`, normal forms `NF`, and the statement `UN`, proved as `SPEta.un` in
`SPEta.Main`. The file imports only Mathlib, and the comparator challenge repeats its definitions
verbatim.
-/

set_option autoImplicit false

namespace SPEta

/-- Pre-terms in locally nameless representation with surjective pairing constants `D`, `F`, `S`. -/
inductive PreTerm : Type where
  | bvar : ℕ → PreTerm
  | fvar : ℕ → PreTerm
  | abs  : PreTerm → PreTerm
  | app  : PreTerm → PreTerm → PreTerm
  | D    : PreTerm
  | F    : PreTerm
  | S    : PreTerm
  deriving DecidableEq, Repr

namespace PreTerm

/-- Variable opening `{k ~> s} t`. -/
def openRec (k : ℕ) (s : PreTerm) : PreTerm → PreTerm
  | .bvar i  => if i = k then s else .bvar i
  | .fvar x  => .fvar x
  | .abs t   => .abs (openRec (k + 1) s t)
  | .app t u => .app (openRec k s t) (openRec k s u)
  | .D       => .D
  | .F       => .F
  | .S       => .S

/-- Top-level opening `t ^ s = {0 ~> s} t`. -/
def openTerm (t s : PreTerm) : PreTerm :=
  openRec 0 s t

instance : HPow PreTerm PreTerm PreTerm where
  hPow := openTerm

/-- Local closure predicate `lc`. -/
inductive lc : PreTerm → Prop where
  | fvar (x : ℕ) : lc (.fvar x)
  | D : lc .D
  | F : lc .F
  | S : lc .S
  | abs (L : Finset ℕ) (t : PreTerm) : (∀ x ∉ L, lc (t ^ PreTerm.fvar x)) → lc (.abs t)
  | app {t u : PreTerm} : lc t → lc u → lc (.app t u)

end PreTerm

open PreTerm (lc)

/-- One-step reduction `t -> t'`. -/
inductive Red : PreTerm → PreTerm → Prop where
  | beta {t u : PreTerm} : lc (.abs t) → lc u → Red (.app (.abs t) u) (t ^ u)
  | fst {t u : PreTerm} : lc t → lc u → Red (.app .F (.app (.app .D t) u)) t
  | snd {t u : PreTerm} : lc t → lc u → Red (.app .S (.app (.app .D t) u)) u
  | sp {t : PreTerm} : lc t → Red (.app (.app .D (.app .F t)) (.app .S t)) t
  | eta {t : PreTerm} : lc t → Red (.abs (.app t (.bvar 0))) t
  | abs (L : Finset ℕ) (t t' : PreTerm) :
      (∀ x ∉ L, Red (t ^ PreTerm.fvar x) (t' ^ PreTerm.fvar x)) → Red (.abs t) (.abs t')
  | appL {t t' u : PreTerm} : Red t t' → lc u → Red (.app t u) (.app t' u)
  | appR {t u u' : PreTerm} : lc t → Red u u' → Red (.app t u) (.app t u')

/-- Conversion `t =c u`. -/
inductive Conv : PreTerm → PreTerm → Prop where
  | red {t u : PreTerm} : Red t u → Conv t u
  | refl (t : PreTerm) : Conv t t
  | symm {t u : PreTerm} : Conv t u → Conv u t
  | trans {t u v : PreTerm} : Conv t u → Conv u v → Conv t v

/-- A pre-term `n` is normal if there is no `n'` with `n -> n'`. -/
def NF (n : PreTerm) : Prop :=
  ¬ ∃ n' : PreTerm, Red n n'

/-- Unique normal forms with respect to conversion. -/
def UN : Prop := ∀ p q : PreTerm, NF p → NF q → Conv p q → p = q

end SPEta
