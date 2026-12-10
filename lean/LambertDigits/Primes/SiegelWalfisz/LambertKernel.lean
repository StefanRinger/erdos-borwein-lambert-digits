module

public import Mathlib.Analysis.Complex.Exponential

/-! # The Lambert-kernel definition

The definition was extracted unchanged in content from the foundations
so that the Abel kernel can be built without the Dirichlet and prime wrapper.
-/

@[expose] public section

noncomputable section

namespace LambertDigits.Primes.SiegelWalfisz

/-- The positive decreasing Lambert remainder kernel; statements always assume `0 < t`. -/
def lambertKernel (t : ℝ) : ℝ := 1 / t - 1 / (Real.exp t - 1)

end LambertDigits.Primes.SiegelWalfisz
