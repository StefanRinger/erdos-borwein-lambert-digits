import LambertDigits.Rates.ArithmeticRemainderBudget
import LambertDigits.Rates.BudgetComparison
import Mathlib.NumberTheory.Chebyshev

/-! Absorption of the genuine common remainder into the optimized quantitative budget. -/
namespace LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology
noncomputable section
variable {a : ℕ} (d : MStarDataDiv a)

theorem divisorDensity_optimized_power_bound :
    ∀ᶠ Y in atTop, LambertDigits.Arithmetic.Model.divisorDensity (D d Y) ≤
      (102/5:ℝ)*(nu d Y)^(-budgetExponent) := by
  filter_upwards [(D_tendsto d).eventually_ge_atTop 3,log_D_lower_eventually d]
    with Y hD hlog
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

theorem smallPrime_ratio_optimized_power_bound :
    ∀ᶠ Y in atTop, ((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) ≤
      6*(nu d Y)^(-dilationExponent) := by
  have hDlim : Tendsto (fun Y => (D d Y:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (D_tendsto d)
  filter_upwards [hDlim.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
    log_D_lower_eventually d,(D_tendsto d).eventually_ge_atTop 3] with Y hpi hlog hD
  simp only [Nat.floor_natCast] at hpi
  have hD0 : (0:ℝ)<D d Y := by exact_mod_cast (show 0<D d Y by omega)
  have hn := activeNu_pos d (Y:ℝ)
  have hp := rpow_pos_of_pos hn dilationExponent
  have hl : 0<log (D d Y:ℝ) := by linarith
  have hcoef : log (4:ℝ)+1≤3 := by rw [log_four_eq_two_log_two]; linarith [erdos_log_two_upper]
  have hpi' : (Nat.primeCounting (D d Y):ℝ)≤3*(D d Y:ℝ)/log (D d Y:ℝ) := by
    exact hpi.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef hD0.le) hl.le)
  rw [LambertDigits.Digits.Foundation.Resonant.smallPrimeWindow_eq_primesLE,Nat.primesLE_card_eq_primeCounting]
  have hr := div_le_div_of_nonneg_right hpi' hD0.le
  have heq : (3*(D d Y:ℝ)/log (D d Y:ℝ))/(D d Y:ℝ)=3/log (D d Y:ℝ) := by field_simp
  rw [heq] at hr
  apply hr.trans
  have hs := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤3) (half_pos hp) hlog
  convert hs using 1 <;> rw [rpow_neg hn.le] <;> ring

theorem logarithmic_remainder_factor_bound (CV : ℝ) (hCV : 0≤CV) :
    ∀ᶠ Y in atTop,
      log (5*nu d Y+CV)/log 2+4 ≤
        ((log (5+CV)+1)/log 2+4)*log (nu d Y) := by
  filter_upwards [(nu_tendsto d).eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (nu_tendsto d)).eventually_ge_atTop 1]
      with Y hn hlog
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

/-- The explicit scalar coefficient after the table-free Erdős bound. -/
def remainderRateConstant (CV : ℝ) : ℝ :=
  (408/5:ℝ)*((log (5+CV)+1)/log 2+4)+120

theorem remainderRateConstant_pos {CV : ℝ} (hCV : 0≤CV) : 0<remainderRateConstant CV := by
  have hh := log_nonneg (by linarith : 1≤5+CV)
  have hl : 0<log (2:ℝ) := log_pos (by norm_num)
  unfold remainderRateConstant
  positivity

theorem literal_remainder_budget_le_rate (CV : ℝ) (hCV : 0≤CV) :
    ∀ᶠ Y in atTop,
      4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+CV)/log 2+4)+
        20*((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) ≤
      remainderRateConstant CV*budgetWeight (nu d Y) := by
  filter_upwards [divisorDensity_optimized_power_bound d,smallPrime_ratio_optimized_power_bound d,
    logarithmic_remainder_factor_bound d CV hCV,
    (nu_tendsto d).eventually (rpow_le_budgetWeight_eventually optimized_exponent_order.2.2.le),
    (nu_tendsto d).eventually_ge_atTop 1] with Y hr hp hf hb hn
  have hlog0 : 0≤log (5*nu d Y+CV)/log 2+4 := by
    have h := log_nonneg (by linarith : 1≤5*nu d Y+CV)
    have hl := log_nonneg (by norm_num : (1:ℝ)≤2)
    positivity
  have hfactor := mul_le_mul hr hf hlog0 (by positivity : 0≤(102/5:ℝ)*(nu d Y)^(-budgetExponent))
  have hfirst := mul_le_mul_of_nonneg_left hfactor (by norm_num : (0:ℝ)≤4)
  have hsecond := mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0:ℝ)≤6))) (by norm_num : (0:ℝ)≤20)
  have hh := add_le_add hfirst hsecond
  convert hh using 1
  · ring
  · unfold remainderRateConstant budgetWeight
    ring

/-- Actual selected common-remainder entropy at the corrected budget scale. -/
theorem selectedData_remainder_rate {B : ℕ} (hB : 2≤B) (theta : ℕ→ℝ)
    (angle : ℝ) (vbar : ℕ→ℤ) (bottom gap : ℕ→ℕ) (reserve : ℕ→ℝ) :
    ∃ CR : ℝ, 0<CR ∧ ∀ᶠ Y in atTop,
      (selectedData d B theta angle vbar bottom gap reserve).remainderCost B Y ≤
        CR*budgetWeight (nu d Y) := by
  obtain ⟨CV,hCV,hbudget⟩ := selectedData_remainder_budget_eventually d hB theta angle vbar bottom gap reserve
  refine ⟨remainderRateConstant CV,remainderRateConstant_pos hCV,?_⟩
  filter_upwards [hbudget,literal_remainder_budget_le_rate d CV hCV] with Y hb hr
  exact hb.trans hr

/-- The same actual selected remainder, in bits per retained symbol. -/
theorem selectedData_remainder_bits_rate {B : ℕ} (hB : 2≤B) (theta : ℕ→ℝ)
    (angle : ℝ) (vbar : ℕ→ℤ) (bottom gap : ℕ→ℕ) (reserve : ℕ→ℝ) :
    ∃ CR : ℝ, 0<CR ∧ ∀ᶠ Y in atTop,
      logb 2 (B:ℝ)*(selectedData d B theta angle vbar bottom gap reserve).remainderCost B Y ≤
        CR*budgetWeight (nu d Y) := by
  obtain ⟨CV,hCV,hbudget⟩ := selectedData_remainder_bits_budget_eventually d hB theta angle vbar bottom gap reserve
  refine ⟨remainderRateConstant CV,remainderRateConstant_pos hCV,?_⟩
  filter_upwards [hbudget,literal_remainder_budget_le_rate d CV hCV] with Y hb hr
  exact hb.trans hr

end
end LambertDigits.Rates.Arithmetic
