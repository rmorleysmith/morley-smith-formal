module

public import TauTrack.HodgeStructures.HodgeClasses
public import TauTrack.Siegel.Hodge
import Mathlib.Tactic

/-!
# The weight-one Hodge structures of the Siegel upper half-space have no Hodge classes

`siegelHodgeStructure Z` (our `Siegel/Hodge.lean`) is the Hodge structure of weight one on `ℤ^{n ⊕ n}`
attached to `Z ∈ ℍ_n`: the first cohomology of the abelian variety `ℂⁿ/(ℤⁿ + Zℤⁿ)`. Odd weight, so
`hodgeClasses_eq_bot_of_odd` applies: **no Hodge classes in any degree** (`hodgeClasses_siegel_eq_bot`).
Hodge classes first appear in `Λ²` (stage 9(b)), which has weight 2.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

namespace TauTrack.HodgeStructures

open TauTrack.Siegel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A weight-one Hodge structure from `ℍ_n` has no Hodge classes.** -/
theorem hodgeClasses_siegel_eq_bot (Z : SiegelUpperHalfSpace n) (k : ℤ) :
    hodgeClasses (siegelHodgeStructure Z) k = ⊥ :=
  hodgeClasses_eq_bot_of_odd _
    (iota_injective_of_flat (TauCeti.Hodge.StandardWeightOne.isBaseChange_latticeToComplex n)) odd_one k

end TauTrack.HodgeStructures
