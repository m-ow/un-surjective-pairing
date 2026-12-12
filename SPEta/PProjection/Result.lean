import SPEta.PProjection.Main
import SPEta.PProjection.DoubledRoot
import SPEta.PProjection.WfBridge

/-!
# `DupStepReach`

`PProjection.dupStepReach`: `DupStepReach`, from `PProjection.dupStepReach_of_doubledRoot` and
`PProjection.doubledRoot` (the copies of a doubling are derived at the parent label,
`PProjection.ParDup`).
-/

namespace SPEta

set_option autoImplicit false

namespace PProjection

open PProjection

/-- **A `DupStep` step from a coherent `Wf` term, read on `NormalFormAt .nil`, is `DupReach`**
(`DupStepReach`). -/
theorem dupStepReach : DupStepReach :=
  PProjection.dupStepReach_of_doubledRoot PProjection.doubledRoot

end PProjection

end SPEta
