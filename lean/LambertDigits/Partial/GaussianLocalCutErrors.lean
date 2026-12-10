import LambertDigits.Partial.GaussianUnitLocalBounds

/-! # The accumulated logarithmic error of the finite Gaussian factors -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Partial
set_option maxRecDepth 4096

private theorem logExcessBound {x a : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) :
    Real.log x - Real.log a ≤ x-a := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hx0 : 0 < x := ha0.trans_le hax
  have hh := Real.log_le_sub_one_of_pos (div_pos hx0 ha0)
  rw [Real.log_div hx0.ne' ha0.ne'] at hh
  have hd : x/a-1 = (x-a)/a := by field_simp <;> ring
  rw [hd] at hh
  apply hh.trans
  apply (div_le_iff₀ ha0).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr ha)]

private theorem oddCutGeOne (p : ℕ) : 1 ≤ (gaussianUnitOddCut p : ℝ) := by
  unfold gaussianUnitOddCut
  push_cast
  have h4 : (0:ℝ) ≤ 1/(p:ℝ)^4 := by positivity
  have h16 : (0:ℝ) ≤ 1/(p:ℝ)^16 := by positivity
  linarith

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exact
ramified-factor logarithmic truncation error is at most 2^-241.
-/
theorem gaussianUnitTwoLogCutError :
    Real.log (gaussianUnitLocalSeries 2 1) - Real.log (gaussianUnitTwoCut : ℝ) ≤
      (2 : ℝ)⁻¹^241 :=
  (logExcessBound (by norm_num [gaussianUnitTwoCut]) gaussianUnitTwoCutLeSeries).trans
    gaussianUnitTwoSeriesTail

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exact inert
logarithmic truncation error is controlled uniformly for p≥3.
-/
theorem gaussianUnitOddLogCutError {p : ℕ} (hp : 3 ≤ p) :
    Real.log (gaussianUnitLocalSeries p 2) - Real.log (gaussianUnitOddCut p : ℝ) ≤
      (3/2 : ℝ) * (3 : ℝ)⁻¹^52 := by
  have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hpi : (p:ℝ)⁻¹ ≤ (3:ℝ)⁻¹ := inv_anti₀ (by norm_num) hpR
  have hp0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have hnum := pow_le_pow_left₀ hp0 hpi 52
  have hden : 0 < 1-(p:ℝ)⁻¹ := by norm_num at hpi; linarith
  have htail : ((p:ℝ)⁻¹)^52/(1-(p:ℝ)⁻¹) ≤ (3/2:ℝ)*(3:ℝ)⁻¹^52 := by
    apply (div_le_iff₀ hden).mpr
    have hpow : 0 ≤ (3:ℝ)⁻¹^52 := by positivity
    norm_num at hpi hnum hpow ⊢
    nlinarith
  exact ((logExcessBound (oddCutGeOne p) (gaussianUnitOddCutLeSeries (by omega))).trans
    (gaussianUnitOddSeriesTail hp)).trans htail

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exact 50 local
odd-factor errors plus the ramified error fit inside 3^-46.
-/
theorem gaussianUnitLocalLogError500 :
    (Real.log (gaussianUnitLocalSeries 2 1) - Real.log (gaussianUnitTwoCut : ℝ)) +
      (∑ p ∈ gaussianInertPrimes500,
        (Real.log (gaussianUnitLocalSeries p 2) - Real.log (gaussianUnitOddCut p : ℝ))) ≤
      (3:ℝ)⁻¹^46 := by
  have hP : ∀ p ∈ gaussianInertPrimes500, 3 ≤ p := by decide
  have hcard : gaussianInertPrimes500.card = 50 := by decide
  have hsum : (∑ p ∈ gaussianInertPrimes500,
      (Real.log (gaussianUnitLocalSeries p 2) - Real.log (gaussianUnitOddCut p : ℝ))) ≤
        50*((3/2:ℝ)*(3:ℝ)⁻¹^52) := by
    calc
      _ ≤ ∑ _p ∈ gaussianInertPrimes500, ((3/2:ℝ)*(3:ℝ)⁻¹^52) :=
        Finset.sum_le_sum (fun p hp => gaussianUnitOddLogCutError (hP p hp))
      _ = _ := by simp only [sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  have hnum : (2:ℝ)⁻¹^241+50*((3/2:ℝ)*(3:ℝ)⁻¹^52) ≤ (3:ℝ)⁻¹^46 := by
    norm_num
  linarith [gaussianUnitTwoLogCutError]

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianUnitTwoLogCutError
#print axioms LambertDigits.Partial.gaussianUnitOddLogCutError
#print axioms LambertDigits.Partial.gaussianUnitLocalLogError500
