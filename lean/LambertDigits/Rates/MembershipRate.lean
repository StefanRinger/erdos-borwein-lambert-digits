import LambertDigits.Rates.BudgetComparison
import LambertDigits.Rates.ArithmeticMembers

/-! # The optimized membership loss has a strictly faster power decay -/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

def membershipConstant (A K : ℝ) : ℝ := 2 + (10 + A) / K^2

theorem membershipConstant_pos {A K : ℝ} (hA : 0 ≤ A) :
    0 < membershipConstant A K := by
  unfold membershipConstant
  have h := div_nonneg (by linarith : 0 ≤ 10 + A) (sq_nonneg K)
  linarith

theorem L0_lower_power_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ Y in atTop, K * (nu d Y)^dilationExponent ≤ (L0 d K Y : ℝ) := by
  filter_upwards [(Real.tendsto_log_atTop.comp (nu_tendsto d)).eventually_ge_atTop 1]
    with Y hlog
  have hp := rpow_pos_of_pos (activeNu_pos d (Y : ℝ)) dilationExponent
  have h := mul_le_mul_of_nonneg_left hlog (mul_nonneg hK hp.le)
  change 1 ≤ log (nu d Y) at hlog
  calc
    _ ≤ K * (nu d Y)^dilationExponent * log (nu d Y) := by simpa only [Function.comp_apply, mul_one] using h
    _ ≤ _ := Nat.le_ceil _

/-- The factor `(log nu)^(-2)` is safely discarded after `log nu ≥ 1`.
The resulting exponent still lies strictly below the final budget exponent. -/
theorem memberOutBound_le_power_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 < K) :
    ∀ᶠ Y in atTop, memberOutBound d A K Y ≤
      membershipConstant A K * (nu d Y)^(1 - 2*dilationExponent) := by
  filter_upwards [L0_lower_power_eventually d hK.le,
    nu_rpow_le_D_eventually d (2*dilationExponent-1),
    (nu_tendsto d).eventually_ge_atTop 1] with Y hL hD hν
  have hn := activeNu_pos d (Y : ℝ)
  have hp := rpow_pos_of_pos hn dilationExponent
  have he : 1 / (nu d Y)^(2*dilationExponent-1) =
      (nu d Y)^(1-2*dilationExponent) := by
    rw [show 1-2*dilationExponent = -(2*dilationExponent-1) by ring, rpow_neg hn.le, one_div]
  have hfirst : 2 / (D d Y : ℝ) ≤ 2*(nu d Y)^(1-2*dilationExponent) := by
    have h := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (rpow_pos_of_pos hn _) hD) (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [he, mul_one_div] using h
  have hden : 0 < K^2 * ((nu d Y)^dilationExponent)^2 := by positivity
  have hdenle : K^2 * ((nu d Y)^dilationExponent)^2 ≤ (L0 d K Y : ℝ)^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hK.le hp.le) hL 2
  have hnum : 10*nu d Y + A ≤ (10+A)*nu d Y := by nlinarith
  have hid : (10+A)*nu d Y / (K^2*((nu d Y)^dilationExponent)^2) =
      ((10+A)/K^2)*(nu d Y)^(1-2*dilationExponent) := by
    rw [rpow_sub hn, rpow_one, show 2*dilationExponent = dilationExponent*2 by ring, rpow_mul hn.le]
    norm_num only [rpow_two]
    field_simp
    <;> ring
  have hsecond : (10*nu d Y+A)/(L0 d K Y : ℝ)^2 ≤
      ((10+A)/K^2)*(nu d Y)^(1-2*dilationExponent) := by
    calc
      _ ≤ (10*nu d Y+A)/(K^2*((nu d Y)^dilationExponent)^2) :=
        div_le_div_of_nonneg_left (by nlinarith) hden hdenle
      _ ≤ ((10+A)*nu d Y)/(K^2*((nu d Y)^dilationExponent)^2) :=
        div_le_div_of_nonneg_right hnum hden.le
      _ = _ := hid
  unfold memberOutBound membershipConstant
  nlinarith

theorem memberOutBound_le_budget_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 < K) :
    ∀ᶠ Y in atTop, memberOutBound d A K Y ≤ membershipConstant A K * budgetWeight (nu d Y) := by
  filter_upwards [memberOutBound_le_power_eventually d hA hK,
    (nu_tendsto d).eventually (rpow_le_budgetWeight_eventually optimized_exponent_order.1.le)]
    with Y hm hp
  exact hm.trans (mul_le_mul_of_nonneg_left hp (membershipConstant_pos hA).le)

/-- The uncentered product term has exponent
`2 - 3*b`, which is strictly smaller than `-p`. -/
theorem memberOutBound_rho_step_le_budget (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {A K κ Cstep : ℝ} (hA : 0 ≤ A) (hK : 0 < K) (hC : 0 ≤ Cstep)
    (hstep : ∀ᶠ Y in atTop, (blockStep d K κ Y : ℝ) ≤ Cstep * nu d Y) :
    ∀ᶠ Y in atTop, memberOutBound d A K Y * varrho d Y * (blockStep d K κ Y : ℝ) ≤
      (2 * membershipConstant A K * Cstep) * budgetWeight (nu d Y) := by
  filter_upwards [memberOutBound_le_power_eventually d hA hK, varrho_bounds_eventually d,
    hstep, (nu_tendsto d).eventually
      (rpow_le_budgetWeight_eventually optimized_exponent_order.2.1.le)]
      with Y hm hr hs hp
  have hn := activeNu_pos d (Y : ℝ)
  have he : (nu d Y)^(1-2*dilationExponent) / (nu d Y)^dilationExponent * nu d Y =
      (nu d Y)^(2-3*dilationExponent) := by
    calc
      _ = (nu d Y)^((1-2*dilationExponent)-dilationExponent) * (nu d Y)^(1:ℝ) := by
        rw [← rpow_sub hn, rpow_one]
      _ = (nu d Y)^(((1-2*dilationExponent)-dilationExponent)+1) := (rpow_add hn _ _).symm
      _ = _ := by congr 1; ring
  have hmc : 0 ≤ membershipConstant A K := (membershipConstant_pos hA).le
  have hnp : 0 ≤ nu d Y := hn.le
  have hmul := mul_le_mul (mul_le_mul hm hr.2 (varrho_pos d Y).le
      (mul_nonneg (membershipConstant_pos hA).le (rpow_nonneg hn.le _))) hs
      (Nat.cast_nonneg _) (by positivity)
  calc
    _ ≤ (membershipConstant A K*(nu d Y)^(1-2*dilationExponent)) *
        (2/(nu d Y)^dilationExponent) * (Cstep*nu d Y) := hmul
    _ = (2*membershipConstant A K*Cstep)*(nu d Y)^(2-3*dilationExponent) := by
      calc
        _ = (2*membershipConstant A K*Cstep)*
            ((nu d Y)^(1-2*dilationExponent)/(nu d Y)^dilationExponent*nu d Y) := by ring
        _ = _ := by rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end LambertDigits.Rates.Arithmetic
