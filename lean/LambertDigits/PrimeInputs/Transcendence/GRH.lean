import LambertDigits.PrimeInputs.Transcendence.Assumptions
import LambertDigits.PrimeInputs.Transcendence.GRHRegion
import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions

/-! # GRH as an additional input for Khale's zero-free region
The GRH proposition is solely a theorem parameter. The proof uses only
the inclusion of the existing Khale region in Re s > 1/2 and the exclusion
of s = 1 by the minimum height.
-/

namespace LambertDigits.PrimeInputs.Transcendence

theorem khale_from_grh : GRHDirichlet → LambertDigits.PrimeInputs.khaleZeroFree := by
  intro hGRH q _ hq χ s him hregion
  exact hGRH q χ s (khale_region_re_gt_half hq him hregion)
    (Or.inr (khale_region_ne_one him))

end LambertDigits.PrimeInputs.Transcendence
