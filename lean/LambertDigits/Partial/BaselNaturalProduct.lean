import LambertDigits.Partial.BaselOddPrimeProduct
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.NumberTheory.PrimeCounting

/-! # Natural-index and literal finite-prime Basel products

The natural-index factors equal one off the actual prime set. Their finite
range products are identified with the literal primesLE products used by
the capped local CRT means.
-/

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Partial

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the real Basel
factor on natural indices, equal to one away from the actual prime set. -/
def baselNaturalFactor (p : ℕ) : ℝ :=
  if p.Prime then 1 - (p : ℝ)⁻¹ ^ 2 else 1

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the exact odd
Basel factor on natural indices, including its literal prime indicator. -/
def baselOddNaturalFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ p ≠ 2 then 1 - (p : ℝ)⁻¹ ^ 2 else 1

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the full real
Basel product converges on natural indices to 6/pi^2. -/
theorem baselNaturalProductHasProd :
    HasProd baselNaturalFactor (6 / Real.pi ^ 2) := by
  have h := (hasProd_subtype_iff_mulIndicator
    (f := fun p : ℕ => 1 - (p : ℝ)⁻¹ ^ 2) (s := {p : ℕ | p.Prime})).mp
    baselPrimeProductHasProd
  convert h using 1
  funext p
  by_cases hp : p.Prime <;> simp [baselNaturalFactor, Set.mulIndicator, hp]

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the real odd
Basel product with its literal natural-prime indicator converges to 8/pi^2. -/
theorem baselOddNaturalProductHasProd :
    HasProd baselOddNaturalFactor (8 / Real.pi ^ 2) := by
  have h := (hasProd_subtype_iff_mulIndicator
    (f := fun p : ℕ => if p = 2 then (1 : ℝ) else 1 - (p : ℝ)⁻¹ ^ 2)
    (s := {p : ℕ | p.Prime})).mp baselOddPrimeExtendedHasProd
  convert h using 1
  funext p
  by_cases hp : p.Prime <;> by_cases hpTwo : p = 2 <;>
    simp [baselOddNaturalFactor, Set.mulIndicator, hp, hpTwo]

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), literal equality
between a capped odd prime product and its natural-index range product. -/
theorem baselOddFiniteProduct (P : ℕ) :
    (∏ p ∈ P.primesLE.erase 2, (1 - (p : ℝ)⁻¹ ^ 2)) =
      ∏ p ∈ range (P + 1), baselOddNaturalFactor p := by
  rw [← Finset.filter_ne', Nat.primesLE_eq_filter_range,
    Finset.filter_filter, Finset.prod_filter]
  rfl

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the actual finite
products over all odd primes up to P converge to the literal value 8/pi^2. -/
theorem baselOddFiniteProductsTendsto :
    Tendsto (fun P : ℕ => ∏ p ∈ P.primesLE.erase 2, (1 - (p : ℝ)⁻¹ ^ 2))
      atTop (𝓝 (8 / Real.pi ^ 2)) := by
  simpa only [baselOddFiniteProduct, Function.comp_def] using
    baselOddNaturalProductHasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the natural-index
odd Basel factors are multipliable, with no convention-dependent value. -/
theorem baselOddNaturalProductMultipliable : Multipliable baselOddNaturalFactor :=
  baselOddNaturalProductHasProd.multipliable

end LambertDigits.Partial
