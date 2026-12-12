import SPEta.Conversion.Valley
import SPEta.ReadBack.OverDD

/-!
# Unique normal forms for λβηSP

`un : UN`: two convertible normal forms of λβηSP are equal.

## Main results

* `ParPlus.dupDev_church_rosser`: `ParPlus.DupDev` is Church–Rosser up to `Sim .nil` on `Good`
  terms.
* `Conversion.start_joinable`: `ReadBack.StartsJoinable`, the starts of convertible terms have
  `DupDev`-reducts related by `Sim .nil`.
* `un`: from `Conversion.start_joinable` by `ReadBack.un_of_startsJoinable`.

`c ∼ d` is `Sim .nil c d`.
-/

namespace SPEta

namespace Conversion

/-- **Joinability of starts**: if `M` is locally closed and convertible to `N`, then `start M`
and `start N` have `DupDev`-reducts `c` and `d` with `c ∼ d`. -/
theorem start_joinable : ReadBack.StartsJoinable :=
  fun _ _ hM hc => joinable_of_conv hM hc

end Conversion

/-- **Unique normal forms for λβηSP**: two convertible normal forms are equal. -/
theorem un : UN :=
  ReadBack.un_of_startsJoinable Conversion.start_joinable

end SPEta
