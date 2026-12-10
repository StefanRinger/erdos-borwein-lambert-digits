import LambertDigits.Rates.Pisot.AlphabetScales
import LambertDigits.Rates.Effective.CoverageSmallErrors

/-! # A finite alphabet budget from supplied spectral data -/

noncomputable section
open Finset Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Pisot
open LambertDigits.Rates.Arithmetic
open scoped Classical

namespace LambertDigits.Pisot.Rates
variable {a q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- `thm:rate-pisot`: the finite alphabet majorant uses
the supplied spectral decomposition, with no chosen asymptotic data.
-/
def spectralAlphabet (D : StableEigenlinesDecomposition A β) (J r : ℕ) : ℕ :=
  cubeAlphabetBound (alphabetGrowthConstant D J) q β r

/-- The literal logarithmic excess coefficient of the supplied alphabet. -/
def spectralAlphabetCoefficient (D : StableEigenlinesDecomposition A β) (J : ℕ) : ℝ :=
  alphabetRateConstant (alphabetGrowthConstant D J) q

theorem spectralAlphabetCoefficient_pos (D : StableEigenlinesDecomposition A β) (J : ℕ) :
    0 < spectralAlphabetCoefficient D J :=
  alphabetRateConstant_pos (alphabetGrowthConstant_pos D J) q

/-- The supplied spectral majorant covers every translated finite itinerary. -/
theorem spectralAlphabet_card (hβ : 1 < β) (D : StableEigenlinesDecomposition A β)
    (J : ℕ) (hJ : 0 < J) (r : ℕ) (θ : CubeTheta q J) :
    (cubeFrameAlphabet A J hJ r θ).card ≤ spectralAlphabet D J r :=
  cubeFrameAlphabet_card_le_bound A J hJ (alphabetGrowthConstant_pos D J).le
    (by linarith) (cubeTorusWords_explicit_growth hβ D J hJ) r θ

/-- The alphabet excess is bounded by the inverse active mass at every scale. -/
theorem spectralAlphabet_excess_of_mass (d : MStarDataDiv a) (hβ : 1 < β)
    (D : StableEigenlinesDecomposition A β) (J Y : ℕ) :
    0 ≤ logb 2 (spectralAlphabet D J (ell d Y) : ℝ)/(ell d Y : ℝ)-logb 2 β ∧
    logb 2 (spectralAlphabet D J (ell d Y) : ℝ)/(ell d Y : ℝ)-logb 2 β ≤
      4*spectralAlphabetCoefficient D J/lambda d Y := by
  have hr : 1 ≤ ell d Y := by
    have hh := LambertDigits.Rates.Effective.word_length_ge_two d Y
    omega
  obtain ⟨h0, hh⟩ := cubeAlphabetBound_rate_at (q := q)
    (alphabetGrowthConstant_pos D J) hβ hr
  have hC := spectralAlphabetCoefficient_pos D J
  have hb := mul_le_mul_of_nonneg_left (retained_log_ratio_le_inv_mass d Y) hC.le
  refine ⟨h0, hh.trans ?_⟩
  convert hb using 1 <;> unfold spectralAlphabetCoefficient <;> ring

/-- Both the capacity and the budget error follow from literal mass tests. -/
theorem spectralAlphabet_budget_of_mass (d : MStarDataDiv a) (hβ : 1 < β)
    (D : StableEigenlinesDecomposition A β) (J Y : ℕ)
    (harith : LambertDigits.Rates.Effective.arithmeticMassThreshold d 2 ≤ lambda d Y)
    (hcoeff : 4*spectralAlphabetCoefficient D J ≤ lambda d Y) :
    0 ≤ logb 2 (spectralAlphabet D J (ell d Y) : ℝ)/(ell d Y : ℝ) ∧
    logb 2 (spectralAlphabet D J (ell d Y) : ℝ)/(ell d Y : ℝ) ≤ logb 2 β+1 ∧
    logb 2 (spectralAlphabet D J (ell d Y) : ℝ)/(ell d Y : ℝ)-logb 2 β ≤
      (4*spectralAlphabetCoefficient D J)*budgetWeight (nu d Y) := by
  obtain ⟨h0, he⟩ := spectralAlphabet_excess_of_mass d hβ D J Y
  have hβlog : 0 < logb 2 β := logb_pos (by norm_num) hβ
  have hm := d.activeScale_pos (Y : ℝ)
  have hcap : 4*spectralAlphabetCoefficient D J/lambda d Y ≤ 1 :=
    (div_le_one hm).mpr hcoeff
  have hW := LambertDigits.Rates.Effective.inv_lambda_le_budget_at d Y
    (LambertDigits.Rates.Effective.nu_ge_exp_one_of_mass d 2 Y harith)
  have hrate := mul_le_mul_of_nonneg_left hW
    (show 0 ≤ 4*spectralAlphabetCoefficient D J by
      have hh := spectralAlphabetCoefficient_pos D J
      positivity)
  refine ⟨by linarith, by linarith, he.trans ?_⟩
  simpa only [mul_one_div] using hrate

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.spectralAlphabetCoefficient_pos
#print axioms LambertDigits.Pisot.Rates.spectralAlphabet_card
#print axioms LambertDigits.Pisot.Rates.spectralAlphabet_excess_of_mass
#print axioms LambertDigits.Pisot.Rates.spectralAlphabet_budget_of_mass
