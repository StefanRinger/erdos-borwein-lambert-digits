import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-! # The real Basel Euler product on the actual prime index type

The complex zeta Euler product is inverted only at its nonzero value and
then transported through the real embedding. Convergence is part of every
product statement; no tprod default value is used.
-/

noncomputable section
open Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the exact real
Basel local factor at an actual natural prime. -/
def baselPrimeFactor (p : Nat.Primes) : ℝ := 1 - ((p : ℕ) : ℝ)⁻¹ ^ 2

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the actual
complex prime product has its nonzero Basel value. -/
theorem baselComplexPrimeProductHasProd :
    HasProd (fun p : Nat.Primes => 1 - ((p : ℕ) : ℂ)⁻¹ ^ 2)
      (6 / (Real.pi : ℂ) ^ 2) := by
  have hz := riemannZeta_eulerProduct_hasProd (s := (2 : ℂ)) (by norm_num)
  have hz' : HasProd (fun p : Nat.Primes =>
      (1 - ((p : ℕ) : ℂ)⁻¹ ^ 2)⁻¹) ((Real.pi : ℂ) ^ 2 / 6) := by
    simpa only [Complex.cpow_neg, Complex.cpow_ofNat, inv_pow, riemannZeta_two] using hz
  have hnonzero : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 := by
    exact div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have h := hz'.inv₀ hnonzero
  simpa only [inv_inv, inv_div] using h

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the real product
over the actual prime type converges to 6/pi^2. -/
theorem baselPrimeProductHasProd :
    HasProd baselPrimeFactor (6 / Real.pi ^ 2) := by
  have hi : Topology.IsInducing (Complex.ofRealHom : ℝ →+* ℂ) :=
    Complex.isometry_ofReal.isEmbedding.isInducing
  apply (hi.hasProd_iff baselPrimeFactor (6 / Real.pi ^ 2)).mp
  simpa only [Function.comp_def, baselPrimeFactor, Complex.ofRealHom_eq_coe,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_ofNat] using
    baselComplexPrimeProductHasProd

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the actual real
prime product is multipliable. -/
theorem baselPrimeProductMultipliable : Multipliable baselPrimeFactor :=
  baselPrimeProductHasProd.multipliable

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the value of the
convergent actual real prime product is exactly 6/pi^2. -/
theorem baselPrimeProduct : (∏' p : Nat.Primes, baselPrimeFactor p) = 6 / Real.pi ^ 2 :=
  baselPrimeProductHasProd.tprod_eq

end LambertDigits.Partial
