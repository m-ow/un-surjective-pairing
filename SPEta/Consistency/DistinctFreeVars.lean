import SPEta.Consistency.TranslationSound

/-!
# Consistency of λβηSP: distinct free variables are not convertible

`conv_fvar`: if `fvar x` and `fvar y` are convertible (`Conv`), then `x = y`. The interleaving
translation (`SPEta.Consistency.Translation`, `SPEta.Consistency.TranslationSound`) sends the
conversion to an `EqvGen BE` chain between `fvar x 0` and `fvar y 0`, where `BE = Par ∪ PE`; both
are inert, so confluence of `BE` (`SPEta.Generic.BranchingLambda.ParallelEta`) makes them equal.
-/

namespace SPEta

set_option autoImplicit false

open SurjectivePairing BranchingLambda in
/-- **Consistency of λβηSP** (via the translation): distinct free variables are not convertible. -/
theorem conv_fvar {x y : ℕ} (h : Conv (.fvar x) (.fvar y)) : x = y := by
  simpa using (inert_fvar x 0).eq_of_eqvGen (inert_fvar y 0) (conv_translate h 0)

end SPEta
