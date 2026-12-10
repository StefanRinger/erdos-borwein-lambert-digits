import LambertDigits.Primes.ShortSums.ContourClosure
import LambertDigits.Primes.ShortSums.Zeros
import LambertDigits.Primes.ShortSums.MeanSums
import LambertDigits.Foundations.Canonical.PrimeInputs.PrimeDistance

/-! `zeroFreeBox` describes the box used and does not count as an
independent analytic component. Growth, the box, and the large-height
block are fully connected. The existing block contracts remain unchanged.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Primes.ShortSums

/-- The box used; no additional independent assumption. -/
def zeroFreeBox : Prop :=
  ∀ᶠ X : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q], 1 ≤ q → (q : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        10 * LambertDigits.Collision.lambda X ≤ |t| → |t| ≤ X ^ (2 : ℕ) →
        ∀ s : ℂ, 1 - width X ≤ s.re →
          |s.im + t| ≤ 4 * LambertDigits.Collision.lambda X + 1 → χ.LFunction s ≠ 0

/-- The exact box used follows from the actual growth component. -/
theorem zero_free_box_of_growth (hW : lFunctionGrowth) :
    zeroFreeBox := by
  simpa only [zeroFreeBox, LambertDigits.PrimeInputs.modulusBound, LambertDigits.Collision.lambda] using
    eventually_nullfree_box_of_growth hW

/-- The existing contour chain with the new width and an explicit
growth parameter; no box hypothesis remains. -/
theorem prime_block_large_height_of_growth (hW : lFunctionGrowth) :
    LambertDigits.PrimeInputs.primeBlockLargeHeight :=
  prime_block_large_height_of_box (zero_free_box_of_growth hW)

/-- Modular connection of two analytic stages now established. -/
theorem prime_block_large_height_of_mean
    (hMittelwert : vinogradovMean) (hSummen : meanToSums) :
    LambertDigits.PrimeInputs.primeBlockLargeHeight :=
  prime_block_large_height_of_growth
    (sums_to_l_growth (hSummen hMittelwert))

/-- Unconditional zero-free box in the form used. -/
theorem zero_free_box : zeroFreeBox :=
  zero_free_box_of_growth l_function_growth

/-- The literal large-height block without Khale, GRH, or a new literature assumption. -/
theorem prime_block_large_height : LambertDigits.PrimeInputs.primeBlockLargeHeight :=
  prime_block_large_height_of_growth l_function_growth

/-- An alternative modular connection through the classical recursion contract. -/
theorem prime_block_large_height_of_recursion
    (hRekursion : classicalMomentRecursion) (hSummen : meanToSums) :
    LambertDigits.PrimeInputs.primeBlockLargeHeight :=
  prime_block_large_height_of_mean
    (vinogradov_mean_of_recursion hRekursion) hSummen

/-- The literal distance contract through the existing composition
theorem. Exactly the requested small- and medium-height contracts remain. -/
theorem prime_distance_without_khale :
    LambertDigits.PrimeInputs.primeBlockSmallHeight → LambertDigits.PrimeInputs.primeBlockMeanHeight →
      LambertDigits.PrimeInputs.primeDistance := by
  intro hklein hmittel
  exact LambertDigits.PrimeInputs.prime_distance_of_blocks hklein
    prime_block_large_height hmittel

#print axioms zero_free_box_of_growth
#print axioms prime_block_large_height_of_growth
#print axioms zero_free_box
#print axioms prime_block_large_height
#print axioms prime_block_large_height_of_recursion
#print axioms prime_distance_without_khale

end LambertDigits.Primes.ShortSums
