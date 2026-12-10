import LambertDigits.Rates.BudgetComparison
import LambertDigits.Rates.TailProbability

/-! # Actual source and truncation errors at the corrected budget scale -/
noncomputable section
open Filter Real LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Topology
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

theorem lambda_pow_div_Y_rpow_tendsto_zero (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun Y : ℕ => lambda d Y^k/(Y : ℝ)^ε) atTop (𝓝 0) := by
  have hu := (profileTailLogLog_pow_div_rpow_tendsto_zero k hε).const_mul ((2:ℝ)^k)
  simp only [mul_zero] at hu
  apply squeeze_zero' ?_ ?_ hu
  · exact Eventually.of_forall fun Y => div_nonneg
      (pow_nonneg (d.activeScale_pos (Y : ℝ)).le _) (rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [d.eventually_activeScale_nat_le_loglog] with Y hm
    have hp := pow_le_pow_left₀ (d.activeScale_pos (Y : ℝ)).le hm k
    simpa only [mul_pow, mul_div_assoc] using
      div_le_div_of_nonneg_right hp (rpow_nonneg (Nat.cast_nonneg Y) ε)

theorem lambda_le_ell (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) :
    lambda d Y ≤ (ell d Y : ℝ) := by
  have hf := Nat.lt_floor_add_one (lambda d Y^2)
  change lambda d Y^2 < (ell d Y : ℝ)+1 at hf
  have hm := d.activeScale_ge_two (Y : ℝ)
  nlinarith

theorem inv_lambda_le_budget_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, 1/lambda d Y ≤ budgetWeight (nu d Y) := by
  filter_upwards [(nu_tendsto d).eventually inv_le_budgetWeight_eventually] with Y hν
  have hn := activeNu_pos d (Y : ℝ)
  have hm := d.activeScale_pos (Y : ℝ)
  have hlog : nu d Y ≤ lambda d Y := log_le_self hm.le
  exact (one_div_le_one_div_of_le hn hlog).trans hν

theorem meanTV_error_le_budget_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, 4/lambda d Y^4 ≤ 4*budgetWeight (nu d Y) := by
  filter_upwards [inv_lambda_le_budget_eventually d] with Y hW
  have hm := d.activeScale_pos (Y : ℝ)
  have hm1 : 1 ≤ lambda d Y := by linarith [d.activeScale_ge_two (Y : ℝ)]
  have hp : lambda d Y ≤ lambda d Y^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hm1 (by decide : (1:ℕ)≤4)
  have h := (one_div_le_one_div_of_le hm hp).trans hW
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤4)

theorem inverse_ell_le_budget_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, 1/(ell d Y : ℝ) ≤ budgetWeight (nu d Y) := by
  filter_upwards [inv_lambda_le_budget_eventually d] with Y hW
  exact (one_div_le_one_div_of_le (d.activeScale_pos (Y : ℝ)) (lambda_le_ell d Y)).trans hW

theorem wordBoundary_le_budget_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, (ell d Y : ℝ)/(Y : ℝ) ≤ budgetWeight (nu d Y) := by
  have ht := lambda_pow_div_Y_rpow_tendsto_zero d 3 (ε:=1) (by norm_num)
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ)<1),
    inv_lambda_le_budget_eventually d, eventually_gt_atTop (0:ℕ)] with Y hsmall hW hY
  have hy : (0:ℝ)<Y := Nat.cast_pos.mpr hY
  have hm := d.activeScale_pos (Y : ℝ)
  simp only [rpow_one] at hsmall
  have hpow := (div_le_one hy).mp hsmall
  have hell : (ell d Y : ℝ) ≤ lambda d Y^2 := Nat.floor_le (sq_nonneg _)
  have hbound : (ell d Y : ℝ)/(Y : ℝ) ≤ 1/lambda d Y := by
    apply (div_le_div_iff₀ hy hm).mpr
    nlinarith [mul_le_mul_of_nonneg_right hell hm.le]
  exact hbound.trans hW

theorem Q_div_N_le_inv_lambda_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, (Q d Y : ℝ)/(N d Y : ℝ) ≤ 1/lambda d Y := by
  have ht := lambda_pow_div_Y_rpow_tendsto_zero d 1 (ε:=1/2) (by norm_num)
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ)<1),
    Q_le_Y_rpow_eventually d (ε:=1/2) (by norm_num), eventually_gt_atTop (0:ℕ)]
      with Y hsmall hQ hY
  have hy : (0:ℝ)<Y := Nat.cast_pos.mpr hY
  have hm := d.activeScale_pos (Y : ℝ)
  have hn : (0:ℝ)<N d Y := by exact_mod_cast hY.trans_le (Y_le_N d Y)
  have hroot := rpow_pos_of_pos hy (1/2:ℝ)
  have hmass : lambda d Y ≤ (Y : ℝ)^(1/2:ℝ) := by
    simpa only [pow_one] using (div_le_one hroot).mp hsmall
  have hmul := mul_le_mul hQ hmass hm.le (rpow_nonneg hy.le (1/2:ℝ))
  have he : (Y : ℝ)^(1/2:ℝ)*(Y : ℝ)^(1/2:ℝ) = Y := by
    rw [← rpow_add hy]
    norm_num
  rw [he] at hmul
  apply (div_le_div_iff₀ hn hm).mpr
  have hYN : (Y : ℝ)≤N d Y := by exact_mod_cast Y_le_N d Y
  linarith

theorem sourceBoundary_le_budget_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, ((Q d Y : ℝ)+(D d Y : ℝ))/(N d Y : ℝ) ≤
      2*budgetWeight (nu d Y) := by
  filter_upwards [Q_div_N_le_inv_lambda_eventually d, lambda_le_Y_eventually d,
    inv_lambda_le_budget_eventually d, eventually_gt_atTop (0:ℕ)] with Y hQ hmass hW hY
  have hy : (0:ℝ)<Y := Nat.cast_pos.mpr hY
  have hD : (0:ℝ)<D d Y := Nat.cast_pos.mpr (D_pos d Y)
  have he : (D d Y : ℝ)/(N d Y : ℝ) = 1/(Y : ℝ) := by
    unfold N
    push_cast
    field_simp
  have hInv := (one_div_le_one_div_of_le (d.activeScale_pos (Y : ℝ)) hmass).trans hW
  rw [add_div, he]
  linarith

/-- The actual complete-count error, tail reserve, flag cost, source
boundary and dyadic endpoint boundary all fit the corrected budget. -/
theorem arithmetic_small_errors_le_budget (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      4/lambda d Y^4 ≤ 4*budgetWeight (nu d Y) ∧
      1/nu d Y ≤ budgetWeight (nu d Y) ∧
      1/(ell d Y : ℝ) ≤ budgetWeight (nu d Y) ∧
      ((Q d Y : ℝ)+(D d Y : ℝ))/(N d Y : ℝ) ≤ 2*budgetWeight (nu d Y) ∧
      (ell d Y : ℝ)/(Y : ℝ) ≤ budgetWeight (nu d Y) := by
  filter_upwards [meanTV_error_le_budget_eventually d,
    (nu_tendsto d).eventually inv_le_budgetWeight_eventually,
    inverse_ell_le_budget_eventually d,sourceBoundary_le_budget_eventually d,
    wordBoundary_le_budget_eventually d] with Y h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,h5⟩

end LambertDigits.Rates.Arithmetic
