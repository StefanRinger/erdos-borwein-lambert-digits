import LambertDigits.Partial.GaussianUnitEulerProduct
import LambertDigits.Partial.GaussianLocalCutErrors

/-! # Exact decimal enclosure of the full analytic Gaussian Euler product

The product is precisely the analytic expression in Equation.
The arithmetic density-to-product identity remains a separate theorem.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Partial
set_option maxRecDepth 4096

private theorem oddCutPositive (p : ℕ) : (0:ℝ) < gaussianUnitOddCut p := by
  unfold gaussianUnitOddCut
  push_cast
  positivity

private theorem twoCutPositive : (0:ℝ) < gaussianUnitTwoCut := by
  norm_num [gaussianUnitTwoCut]

private theorem finiteFactorReal :
    (gaussianUnitFiniteFactor : ℝ) =
      4*(gaussianUnitTwoCut:ℝ)*∏ p ∈ gaussianInertPrimes500, (gaussianUnitOddCut p : ℝ) := by
  simp only [gaussianUnitFiniteFactor, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_prod]

private theorem finiteFactorLog :
    Real.log (gaussianUnitFiniteFactor : ℝ) =
      Real.log 4 + Real.log (gaussianUnitTwoCut : ℝ) +
        ∑ p ∈ gaussianInertPrimes500, Real.log (gaussianUnitOddCut p : ℝ) := by
  rw [finiteFactorReal, Real.log_mul (mul_ne_zero (by norm_num) twoCutPositive.ne')
    (Finset.prod_ne_zero_iff.mpr (fun p _ => (oddCutPositive p).ne')),
    Real.log_mul (by norm_num : (4:ℝ) ≠ 0) twoCutPositive.ne',
    Real.log_prod (fun p _ => (oddCutPositive p).ne')]

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the logarithm of
the numerator of the complete convergent analytic product.
-/
def gaussianUnitEulerLog : ℝ :=
  Real.log 4 + Real.log (gaussianUnitLocalSeries 2 1) +
    ∑' p : ℕ, gaussianInertLogTerm p

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the proved error
budget encloses the full exact logarithm between its finite cut and ε above it.
-/
theorem gaussianUnitEulerLogEnclosure :
    Real.log (gaussianUnitFiniteFactor : ℝ) ≤ gaussianUnitEulerLog ∧
      gaussianUnitEulerLog ≤ Real.log (gaussianUnitFiniteFactor : ℝ) +
        (gaussianUnitTailAllowance : ℝ) := by
  have hP : ∀ p ∈ gaussianInertPrimes500, 3 ≤ p := by decide
  have hlocal := gaussianUnitLocalLogError500
  rw [Finset.sum_sub_distrib] at hlocal
  have htail := gaussianInertLogTermTailBound 500 (by decide)
  have htail0 : (0:ℝ) ≤ ∑' k : ℕ, gaussianInertLogTerm (k+500+1) := by
    apply tsum_nonneg
    intro k
    exact Real.log_nonneg (gaussianInertEulerFactorGeOne _)
  have htwo : Real.log (gaussianUnitTwoCut : ℝ) ≤
      Real.log (gaussianUnitLocalSeries 2 1) :=
    Real.log_le_log twoCutPositive gaussianUnitTwoCutLeSeries
  have hodd : (∑ p ∈ gaussianInertPrimes500, Real.log (gaussianUnitOddCut p : ℝ)) ≤
      ∑ p ∈ gaussianInertPrimes500, Real.log (gaussianUnitLocalSeries p 2) := by
    exact Finset.sum_le_sum (fun p hp => Real.log_le_log (oddCutPositive p)
      (gaussianUnitOddCutLeSeries (by have := hP p hp; omega)))
  have heps : (gaussianUnitTailAllowance : ℝ) =
      2/(3*(500:ℝ)^3)+(3:ℝ)⁻¹^46 := by norm_num [gaussianUnitTailAllowance]
  rw [gaussianUnitEulerLog, gaussianInertLogSplit500, finiteFactorLog, heps]
  constructor <;> linarith

private theorem expLeGeometric {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1/(1-x) := by
  have h := Real.add_one_le_exp (-x)
  have hb : 1-x ≤ Real.exp (-x) := by linarith
  have hi := inv_anti₀ (by linarith : 0 < 1-x) hb
  simpa only [Real.exp_neg, inv_inv, one_div] using hi

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the full exact
analytic product is enclosed by the two already certified finite rational expressions.
-/
theorem gaussianUnitEulerProductEnclosure :
    (gaussianUnitFiniteFactor : ℝ)/Real.pi^2 ≤ gaussianUnitEulerProduct ∧
      gaussianUnitEulerProduct ≤ (gaussianUnitFiniteFactor : ℝ)/Real.pi^2 /
        (1-(gaussianUnitTailAllowance:ℝ)) := by
  have hF : (0:ℝ) < gaussianUnitFiniteFactor := by
    exact_mod_cast gaussianUnitFiniteFactorPositive
  have hl := gaussianUnitEulerLogEnclosure
  have hlo : (gaussianUnitFiniteFactor : ℝ) ≤ Real.exp gaussianUnitEulerLog := by
    simpa only [Real.exp_log hF] using Real.exp_le_exp.mpr hl.1
  have hup : Real.exp gaussianUnitEulerLog ≤
      (gaussianUnitFiniteFactor:ℝ)/(1-(gaussianUnitTailAllowance:ℝ)) := by
    calc
      _ ≤ Real.exp (Real.log (gaussianUnitFiniteFactor:ℝ)+(gaussianUnitTailAllowance:ℝ)) :=
        Real.exp_le_exp.mpr hl.2
      _ = (gaussianUnitFiniteFactor:ℝ)*Real.exp (gaussianUnitTailAllowance:ℝ) := by
        rw [Real.exp_add, Real.exp_log hF]
      _ ≤ (gaussianUnitFiniteFactor:ℝ)*(1/(1-(gaussianUnitTailAllowance:ℝ))) :=
        mul_le_mul_of_nonneg_left (expLeGeometric gaussianUnitTailAllowanceSmall.2) hF.le
      _ = _ := by ring
  rw [gaussianUnitEulerProductEqExp]
  change (gaussianUnitFiniteFactor:ℝ)/Real.pi^2 ≤ Real.exp gaussianUnitEulerLog/Real.pi^2 ∧
    Real.exp gaussianUnitEulerLog/Real.pi^2 ≤ _
  constructor
  · exact div_le_div_of_nonneg_right hlo (sq_nonneg Real.pi)
  · have hh := div_le_div_of_nonneg_right hup (sq_nonneg Real.pi)
    convert hh using 1 <;> ring

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the literal full analytic product lies strictly between the stated decimal endpoints.
This theorem does not assume or assert the separate original density identity.
-/
theorem gaussianUnitEulerProductInterval :
    (51471917/10^8 : ℝ) < gaussianUnitEulerProduct ∧
      gaussianUnitEulerProduct < (51471918/10^8 : ℝ) :=
  ⟨gaussianUnitFiniteLowerBound.trans_le gaussianUnitEulerProductEnclosure.1,
    gaussianUnitEulerProductEnclosure.2.trans_lt gaussianUnitFiniteEnlargedUpperBound⟩

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianUnitEulerLogEnclosure
#print axioms LambertDigits.Partial.gaussianUnitEulerProductEnclosure
#print axioms LambertDigits.Partial.gaussianUnitEulerProductInterval
