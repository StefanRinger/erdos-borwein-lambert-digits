import LambertDigits.Partial.GaussianPrimeLogTails
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # The convergent analytic Euler product in the Gaussian unit formula

This file formalizes the literal right-hand product of Equation.
Its identification with the original arithmetic density is separate.
-/
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the inert prime
Euler factor, extended by one to all other natural indices.
-/
def gaussianInertEulerFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ p % 4 = 3 then gaussianUnitLocalSeries p 2 else 1

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the logarithm of
the actual sparse local factor, extended by zero off inert primes.
-/
def gaussianInertLogTerm (p : ℕ) : ℝ := Real.log (gaussianInertEulerFactor p)

/-- Paper: eq:gaussian-unit-mass (Equation G.6), every exact inert
Euler factor is at least one.
-/
theorem gaussianInertEulerFactorGeOne (p : ℕ) : 1 ≤ gaussianInertEulerFactor p := by
  unfold gaussianInertEulerFactor
  split_ifs with hp
  · exact gaussianUnitLocalSeriesGeOne hp.1.two_le (by decide)
  · exact le_rfl

private theorem inertLogTermNonnegative (p : ℕ) : 0 ≤ gaussianInertLogTerm p :=
  Real.log_nonneg (gaussianInertEulerFactorGeOne p)

private theorem inertLogTermBound (p : ℕ) : gaussianInertLogTerm p ≤ 2/(p:ℝ)^4 := by
  unfold gaussianInertLogTerm gaussianInertEulerFactor
  split_ifs with hp
  · exact (gaussianUnitOddLogBound hp.1.two_le).2
  · simp only [Real.log_one]
    positivity

private theorem inertLogTailSummable (P : ℕ) (hP : 0 < P) :
    Summable (fun k : ℕ => gaussianInertLogTerm (k+P+1)) := by
  apply Summable.of_nonneg_of_le (fun k => inertLogTermNonnegative _)
    (fun k => ?_)
    ((gaussianFourthTailSummable P hP).mul_left 2)
  simpa only [Nat.cast_add, Nat.cast_one, add_comm (k:ℝ) (P:ℝ), mul_one_div]
    using inertLogTermBound (k+P+1)

/-- Paper: eq:gaussian-unit-mass (Equation G.6), convergence of the
full sum of logarithms, on actual prime factors.
-/
theorem gaussianInertLogSummable : Summable gaussianInertLogTerm := by
  apply (summable_nat_add_iff 2).mp
  simpa only [Nat.add_assoc] using inertLogTailSummable 1 (by decide)

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the literal
logarithmic product-tail bound after the finite prime cutoff.
-/
theorem gaussianInertLogTermTailBound (P : ℕ) (hP : 0 < P) :
    (∑' k : ℕ, gaussianInertLogTerm (k+P+1)) ≤ 2/(3*(P:ℝ)^3) := by
  have hs := inertLogTailSummable P hP
  have hg := (gaussianFourthTailSummable P hP).mul_left 2
  have hb : ∀ k : ℕ, gaussianInertLogTerm (k+P+1) ≤
      2*(1/((P:ℝ)+(k:ℝ)+1)^4) := by
    intro k
    simpa only [Nat.cast_add, Nat.cast_one, add_comm (k:ℝ) (P:ℝ), mul_one_div]
      using inertLogTermBound (k+P+1)
  apply (hs.tsum_le_tsum hb hg).trans
  rw [tsum_mul_left]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (gaussianFourthTailBound P hP) (by norm_num : (0:ℝ)≤2)

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exactly
enumerated finite product has precisely the corresponding finite log sum.
-/
theorem gaussianInertLogCut500 :
    (∑ p ∈ range 501, gaussianInertLogTerm p) =
      ∑ p ∈ gaussianInertPrimes500, Real.log (gaussianUnitLocalSeries p 2) := by
  rw [gaussianInertPrimes500Exact, Nat.primesLE_eq_filter_range, Finset.filter_filter,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  unfold gaussianInertLogTerm gaussianInertEulerFactor
  split_ifs <;> simp_all only [Real.log_one]

/-- Paper: eq:gaussian-unit-mass (Equation G.6), exact separation
of the finite factors and the infinite tail at P=500.
-/
theorem gaussianInertLogSplit500 :
    (∑' p : ℕ, gaussianInertLogTerm p) =
      (∑ p ∈ gaussianInertPrimes500, Real.log (gaussianUnitLocalSeries p 2)) +
      (∑' k : ℕ, gaussianInertLogTerm (k+500+1)) := by
  have hh := gaussianInertLogSummable.sum_add_tsum_nat_add 501
  rw [gaussianInertLogCut500] at hh
  simpa only [Nat.add_assoc] using hh.symm

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the full exact
inert prime product converges to the exponential of its logarithmic sum.
-/
theorem gaussianInertEulerHasProd :
    HasProd gaussianInertEulerFactor (Real.exp (∑' p : ℕ, gaussianInertLogTerm p)) :=
  Real.hasProd_of_hasSum_log
    (fun p => lt_of_lt_of_le zero_lt_one (gaussianInertEulerFactorGeOne p))
    gaussianInertLogSummable.hasSum

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the literal analytic
right-hand side, without an unproved identification with the arithmetic density.
-/
def gaussianUnitEulerProduct : ℝ :=
  4 * gaussianUnitLocalSeries 2 1 * (∏' p : ℕ, gaussianInertEulerFactor p) / Real.pi^2

/-- Paper: eq:gaussian-unit-mass (Equation G.6), exact logarithmic
form of the convergent analytic Euler product.
-/
theorem gaussianUnitEulerProductEqExp :
    gaussianUnitEulerProduct =
      Real.exp (Real.log 4 + Real.log (gaussianUnitLocalSeries 2 1) +
        (∑' p : ℕ, gaussianInertLogTerm p)) / Real.pi^2 := by
  have hpos : 0 < gaussianUnitLocalSeries 2 1 :=
    lt_of_lt_of_le zero_lt_one (gaussianUnitLocalSeriesGeOne (by decide) (by decide))
  rw [gaussianUnitEulerProduct, gaussianInertEulerHasProd.tprod_eq,
    Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<4), Real.exp_log hpos]

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianInertEulerFactorGeOne
#print axioms LambertDigits.Partial.gaussianInertLogSummable
#print axioms LambertDigits.Partial.gaussianInertLogTermTailBound
#print axioms LambertDigits.Partial.gaussianInertLogCut500
#print axioms LambertDigits.Partial.gaussianInertLogSplit500
#print axioms LambertDigits.Partial.gaussianInertEulerHasProd
#print axioms LambertDigits.Partial.gaussianUnitEulerProductEqExp
