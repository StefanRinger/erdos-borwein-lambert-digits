import LambertDigits.Rates.Effective.CoverageMembers
import LambertDigits.Rates.Effective.ArithmeticTests
import LambertDigits.Rates.MertensGlobal
import LambertDigits.Rates.ArithmeticRemainderTwentyFiveBudget

/-! # Explicit common-remainder rate with variance constant twenty-five

`thm:rate`, condition Q2. The global prime-counting bound
is used at its literal constant `4`; the resulting remainder constant
has `160` as its last summand. Every test holds at every larger mass.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- The logarithmic mass needed for the finite remainder estimates. -/
def remainderNuThreshold : ℝ := max (exp 1) coverageRoughnessNuThreshold

/-- One literal mass threshold for the complete actual Q2 rate. -/
def remainderMassThreshold (d : MStarDataDiv a) (B : ℕ) : ℝ :=
  max (arithmeticMassThreshold d B) (exp remainderNuThreshold)

/-- The finite logarithmic dilation test, with no asymptotic witness. -/
theorem remainder_dilation_bounds_at (d : MStarDataDiv a) (Y : ℕ)
    (hν : coverageRoughnessNuThreshold ≤ nu d Y) :
    16 ≤ D d Y ∧ (nu d Y)^dilationExponent / 2 ≤ log (D d Y : ℝ) := by
  have hroot : (202 : ℝ)^(1/dilationExponent) ≤ nu d Y := (le_max_left _ _).trans hν
  have hpow : 202 ≤ (nu d Y)^dilationExponent := by
    have hh := rpow_le_rpow (by positivity : 0 ≤ (202 : ℝ)^(1/dilationExponent))
      hroot dilationExponent_pos.le
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 202),
      one_div_mul_cancel dilationExponent_pos.ne', rpow_one] at hh
    exact hh
  have hD1 : (1 : ℝ) ≤ D d Y := by exact_mod_cast D_pos d Y
  have hf := Nat.lt_floor_add_one (exp ((nu d Y)^dilationExponent))
  change exp ((nu d Y)^dilationExponent) < (D d Y : ℝ) + 1 at hf
  have hlog := log_le_log (exp_pos _) (show exp ((nu d Y)^dilationExponent) ≤
      2 * (D d Y : ℝ) by linarith)
  rw [log_exp, log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)] at hlog
  constructor
  · apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    linarith [add_one_le_exp ((nu d Y)^dilationExponent)]
  · linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 2)]

theorem divisorDensity_optimized_power_bound_at (d : MStarDataDiv a) (Y : ℕ)
    (hD : 3 ≤ D d Y) (hlog : (nu d Y)^dilationExponent / 2 ≤ log (D d Y : ℝ)) :
    LambertDigits.Arithmetic.Model.divisorDensity (D d Y) ≤
      (102/5:ℝ)*(nu d Y)^(-budgetExponent) := by
  have hn := activeNu_pos d (Y:ℝ)
  have hp := rpow_pos_of_pos hn dilationExponent
  have hpow := rpow_le_rpow_of_nonpos (half_pos hp) hlog (neg_nonpos.mpr fordExponent_pos.le)
  have he : ((nu d Y)^dilationExponent/2)^(-fordExponent) =
      (nu d Y)^(-budgetExponent)*(2:ℝ)^fordExponent := by
    rw [div_rpow hp.le (by norm_num),←rpow_mul hn.le]
    rw [show dilationExponent*(-fordExponent) = -budgetExponent by rw [budgetExponent_eq_product]; ring]
    rw [rpow_neg (by norm_num : (0:ℝ)≤2),div_eq_mul_inv,inv_inv]
  rw [he] at hpow
  have ht : (2:ℝ)^fordExponent≤2 := by
    have hh := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by linarith [fordExponent_lt_one_tenth] : fordExponent≤1)
    simpa only [rpow_one] using hh
  have hh := (divisorDensity_le_effective_erdos hD).trans
    (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤51/5))
  have ht' := mul_le_mul_of_nonneg_left ht (rpow_nonneg hn.le (-budgetExponent))
  nlinarith

/-- The global constant `4` in the prime-counting estimate yields `8` here. -/
theorem smallPrime_ratio_optimized_power_bound_at (d : MStarDataDiv a) (Y : ℕ)
    (hD : 3 ≤ D d Y) (hlog : (nu d Y)^dilationExponent / 2 ≤ log (D d Y : ℝ)) :
    ((smallPrimeWindow (D d Y)).card : ℝ) / (D d Y : ℝ) ≤
      8 * (nu d Y)^(-dilationExponent) := by
  have hD0 : (0 : ℝ) < D d Y := by exact_mod_cast (show 0 < D d Y by omega)
  have hn := activeNu_pos d (Y : ℝ)
  have hp := rpow_pos_of_pos hn dilationExponent
  have hpi := primeCounting_le_four_div_log (show (1 : ℝ) < D d Y by exact_mod_cast (show 1 < D d Y by omega))
  simp only [Nat.floor_natCast] at hpi
  rw [LambertDigits.Digits.Foundation.Resonant.smallPrimeWindow_eq_primesLE, Nat.primesLE_card_eq_primeCounting]
  have hr := div_le_div_of_nonneg_right hpi hD0.le
  have heq : (4 * (D d Y : ℝ) / log (D d Y : ℝ)) / (D d Y : ℝ) =
      4 / log (D d Y : ℝ) := by field_simp
  rw [heq] at hr
  apply hr.trans
  have hs := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (half_pos hp) hlog
  convert hs using 1 <;> rw [rpow_neg hn.le] <;> ring

theorem logarithmic_remainder_factor_bound_at (d : MStarDataDiv a)
    (CV : ℝ) (hCV : 0 ≤ CV) (Y : ℕ) (hν : exp 1 ≤ nu d Y) :
   
      log (5*nu d Y+CV)/log 2+4 ≤
        ((log (5+CV)+1)/log 2+4)*log (nu d Y) := by
  have hn : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hν
  have hlog : 1 ≤ log (nu d Y) := by simpa only [log_exp] using log_le_log (exp_pos (1 : ℝ)) hν
  change 1≤log (nu d Y) at hlog
  have hn0 := activeNu_pos d (Y:ℝ)
  have hc : 0<5+CV := by linarith
  have hm : 5*nu d Y+CV≤(5+CV)*nu d Y := by nlinarith
  have hl := log_le_log (by linarith : 0<5*nu d Y+CV) hm
  rw [log_mul hc.ne' hn0.ne'] at hl
  change log (5*nu d Y+CV)≤log (5+CV)+log (nu d Y) at hl
  have hl2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have hconst : 0≤log (5+CV)/log 2+4 := by
    have hh := log_nonneg (by linarith : 1≤5+CV)
    positivity
  have hmul := mul_le_mul_of_nonneg_left hlog hconst
  have hdiv := div_le_div_of_nonneg_right hl hl2.le
  ring_nf at hmul hdiv ⊢
  linarith

/-- The fully numerical bit coefficient for the common remainder, with `CV = 25`. -/
def explicitRemainderConstant : ℝ :=
  (408 / 5 : ℝ) * ((log 30 + 1) / log 2 + 4) + 160

theorem explicitRemainderConstant_pos : 0 < explicitRemainderConstant := by
  have hh := log_nonneg (by norm_num : (1 : ℝ) ≤ 30)
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  unfold explicitRemainderConstant
  positivity

/-- Every term of the literal remainder budget has a finite rate bound. -/
theorem literal_remainder_budget_le_rate_at (d : MStarDataDiv a) (Y : ℕ)
    (hν : remainderNuThreshold ≤ nu d Y) :
    4 * LambertDigits.Arithmetic.Model.divisorDensity (D d Y) * (log (5 * nu d Y + 25) / log 2 + 4) +
      20 * ((smallPrimeWindow (D d Y)).card : ℝ) / (D d Y : ℝ) ≤
        explicitRemainderConstant * budgetWeight (nu d Y) := by
  have hνe : exp 1 ≤ nu d Y := (le_max_left _ _).trans hν
  have hrough : coverageRoughnessNuThreshold ≤ nu d Y := (le_max_right _ _).trans hν
  obtain ⟨hD, hlog⟩ := remainder_dilation_bounds_at d Y hrough
  have hr := divisorDensity_optimized_power_bound_at d Y (by omega) hlog
  have hp := smallPrime_ratio_optimized_power_bound_at d Y (by omega) hlog
  have hf := logarithmic_remainder_factor_bound_at d 25 (by norm_num) Y hνe
  have hb := rpow_le_budgetWeight_at optimized_exponent_order.2.2.le hνe
  have hn : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hνe
  have hlog0 : 0 ≤ log (5 * nu d Y + 25) / log 2 + 4 := by
    have hh := log_nonneg (by linarith : 1 ≤ 5 * nu d Y + 25)
    have hl := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  have hfactor := mul_le_mul hr hf hlog0 (by positivity : 0 ≤ (102 / 5 : ℝ) * (nu d Y)^(-budgetExponent))
  have hfirst := mul_le_mul_of_nonneg_left hfactor (by norm_num : (0 : ℝ) ≤ 4)
  have hsecond := mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0 : ℝ) ≤ 8))) (by norm_num : (0 : ℝ) ≤ 20)
  have hh := add_le_add hfirst hsecond
  convert hh using 1
  · ring
  · unfold explicitRemainderConstant budgetWeight
    norm_num only [show (5 + 25 : ℝ) = 30 by norm_num]
    ring

/-- `thm:rate`, Q2: the actual selected remainder obeys the literal
bit rate at every active mass above the one displayed threshold.
-/
theorem selectedData_remainder_bits_rate_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) (theta : ℕ → ℝ) (angle : ℝ) (vbar : ℕ → ℤ)
    (bottom gap : ℕ → ℕ) (reserve : ℕ → ℝ) (Y : ℕ)
    (hmass : remainderMassThreshold d B ≤ lambda d Y) :
    logb 2 (B : ℝ) * (selectedData d B theta angle vbar bottom gap reserve).remainderCost B Y ≤
      explicitRemainderConstant * budgetWeight (nu d Y) := by
  have harith : arithmeticMassThreshold d B ≤ lambda d Y := (le_max_left _ _).trans hmass
  have hν : remainderNuThreshold ≤ nu d Y := by
    have hh := log_le_log (exp_pos remainderNuThreshold) ((le_max_right _ _).trans hmass)
    simpa only [log_exp, nu, activeNu] using hh
  obtain ⟨hD, hDlog⟩ := dilation_remainder_tests d B Y harith
  have hb := selectedData_remainder_bits_twentyfive_at d hB theta angle vbar bottom gap reserve Y
    (mass_ge_4096 d B Y harith) (nu_ge_198 d B Y harith) hD hDlog
    (repeated_boundary_le_one d B Y harith) (two_modulus_le_sample d B Y harith)
    (exceptional_primes_le_dilation d B Y harith) (offsets_le_sample d hB Y harith)
    (word_length_ge_two d Y) (read_length_bounds d hB Y harith).2
  exact hb.trans (literal_remainder_budget_le_rate_at d Y hν)

/-- The same actual remainder rate normalized by the digit entropy. -/
theorem selectedData_remainder_rate_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) (theta : ℕ → ℝ) (angle : ℝ) (vbar : ℕ → ℤ)
    (bottom gap : ℕ → ℕ) (reserve : ℕ → ℝ) (Y : ℕ)
    (hmass : remainderMassThreshold d B ≤ lambda d Y) :
    (selectedData d B theta angle vbar bottom gap reserve).remainderCost B Y ≤
      (explicitRemainderConstant / logb 2 (B : ℝ)) * budgetWeight (nu d Y) := by
  have hh := selectedData_remainder_bits_rate_of_mass d hB theta angle vbar bottom gap reserve Y hmass
  have hb : 0 < logb 2 (B : ℝ) := digit_entropy_pos hB
  have hdiv : (selectedData d B theta angle vbar bottom gap reserve).remainderCost B Y ≤
      (explicitRemainderConstant * budgetWeight (nu d Y)) / logb 2 (B : ℝ) :=
    (le_div_iff₀ hb).mpr (by simpa only [mul_comm] using hh)
  simpa only [div_mul_eq_mul_div] using hdiv

#print axioms remainder_dilation_bounds_at
#print axioms divisorDensity_optimized_power_bound_at
#print axioms smallPrime_ratio_optimized_power_bound_at
#print axioms logarithmic_remainder_factor_bound_at
#print axioms explicitRemainderConstant_pos
#print axioms literal_remainder_budget_le_rate_at
#print axioms selectedData_remainder_bits_rate_of_mass
#print axioms selectedData_remainder_rate_of_mass
end LambertDigits.Rates.Effective
