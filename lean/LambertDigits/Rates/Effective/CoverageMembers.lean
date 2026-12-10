import LambertDigits.Rates.Effective.CoverageGain

/-! # Finite membership losses in the explicit coverage budget

`thm:rate`. The literal mask constant remains
an argument here; the arithmetic endpoint fixes it to `30`.
-/
noncomputable section
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- Finite domination of all exponents below the corrected budget exponent. -/
theorem rpow_le_budgetWeight_at {e ν : ℝ} (he : e ≤ -budgetExponent)
    (hν : exp 1 ≤ ν) : ν^e ≤ budgetWeight ν := by
  have hν1 : 1 ≤ ν := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hν
  have hlog : 1 ≤ log ν := by simpa only [log_exp] using log_le_log (exp_pos (1 : ℝ)) hν
  have hp := rpow_le_rpow_of_exponent_le hν1 he
  have hh := mul_le_mul_of_nonneg_left hlog (rpow_nonneg (by linarith : 0 ≤ ν) (-budgetExponent))
  unfold budgetWeight
  nlinarith

theorem L0_lower_power_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K : ℝ} (hK : 0 ≤ K) (Y : ℕ) (hν : exp 1 ≤ nu d Y) :
    K * (nu d Y)^dilationExponent ≤ (L0 d K Y : ℝ) := by
  have hlog : 1 ≤ log (nu d Y) := by simpa only [log_exp] using log_le_log (exp_pos (1 : ℝ)) hν
  have hp := rpow_pos_of_pos (activeNu_pos d (Y : ℝ)) dilationExponent
  have h := mul_le_mul_of_nonneg_left hlog (mul_nonneg hK hp.le)
  change 1 ≤ log (nu d Y) at hlog
  calc
    _ ≤ K * (nu d Y)^dilationExponent * log (nu d Y) := by simpa only [Function.comp_apply, mul_one] using h
    _ ≤ _ := Nat.le_ceil _

theorem memberOutBound_le_power_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 < K) (Y : ℕ)
    (hνe : exp 1 ≤ nu d Y) (hD : (nu d Y)^(2*dilationExponent-1) ≤ (D d Y : ℝ)) :
    memberOutBound d A K Y ≤
      membershipConstant A K * (nu d Y)^(1 - 2*dilationExponent) := by
  have hL := L0_lower_power_at d hK.le Y hνe
  have hν : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hνe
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

/-- Finite membership cost at the budget scale. -/
theorem memberOutBound_le_budget_at (d : MStarDataDiv a)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 < K) (Y : ℕ)
    (hν : exp 1 ≤ nu d Y) (hD : (nu d Y)^(2*dilationExponent-1) ≤ (D d Y : ℝ)) :
    memberOutBound d A K Y ≤ membershipConstant A K * budgetWeight (nu d Y) := by
  have hm := memberOutBound_le_power_at d hA hK Y hν hD
  have hp := rpow_le_budgetWeight_at optimized_exponent_order.1.le hν
  exact hm.trans (mul_le_mul_of_nonneg_left hp (membershipConstant_pos hA).le)

theorem memberOutBound_rho_step_le_budget_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {A K κ Cstep : ℝ} (hA : 0 ≤ A) (hK : 0 < K) (hC : 0 ≤ Cstep)
    (Y : ℕ) (hν : exp 1 ≤ nu d Y)
    (hD : (nu d Y)^(2*dilationExponent-1) ≤ (D d Y : ℝ))
    (hr : varrho d Y ≤ 2 / (nu d Y)^dilationExponent)
    (hs : (blockStep d K κ Y : ℝ) ≤ Cstep * nu d Y) :
    memberOutBound d A K Y * varrho d Y * (blockStep d K κ Y : ℝ) ≤
      (2 * membershipConstant A K * Cstep) * budgetWeight (nu d Y) := by
  have hm := memberOutBound_le_power_at d hA hK Y hν hD
  have hp := rpow_le_budgetWeight_at optimized_exponent_order.2.1.le hν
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
  have hmul := mul_le_mul (mul_le_mul hm hr (varrho_pos d Y).le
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

/-- The lower roughness bound and the literal ceiling retain every logarithmic hit. -/
theorem varrho_mul_L0_lower_at (d : MStarDataDiv a) {K : ℝ}
    (hK : 0 ≤ K) (Y : ℕ) (hν : 1 ≤ nu d Y)
    (hr : 1 / (3 * (nu d Y)^dilationExponent) ≤ varrho d Y) :
    (K / 3) * log (nu d Y) ≤ varrho d Y * (L0 d K Y : ℝ) := by
  have hn := activeNu_pos d (Y : ℝ)
  have hp := rpow_pos_of_pos hn dilationExponent
  have hL : K * (nu d Y)^dilationExponent * log (nu d Y) ≤ (L0 d K Y : ℝ) := Nat.le_ceil _
  have hh := mul_le_mul hr hL
    (mul_nonneg (mul_nonneg hK hp.le) (log_nonneg hν)) (varrho_pos d Y).le
  calc
    _ = (1 / (3 * (nu d Y)^dilationExponent)) *
        (K * (nu d Y)^dilationExponent * log (nu d Y)) := by field_simp [hp.ne'] <;> ring
    _ ≤ _ := hh

/-- A finite quadratic bound for the literal no-hit probability. -/
theorem no_hit_le_inv_sq_at (d : MStarDataDiv a) {K c : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hlarge : 6 ≤ c * K) (Y : ℕ)
    (hν : 1 ≤ nu d Y) (hr : 1 / (3 * (nu d Y)^dilationExponent) ≤ varrho d Y) :
    exp (-c * (varrho d Y * (L0 d K Y : ℝ))) ≤ (nu d Y)^(-2 : ℝ) := by
  have hL := varrho_mul_L0_lower_at d hK Y hν hr
  rw [rpow_def_of_pos (activeNu_pos d (Y : ℝ))]
  apply exp_le_exp.mpr
  have hl := log_nonneg hν
  nlinarith

#print axioms rpow_le_budgetWeight_at
#print axioms L0_lower_power_at
#print axioms memberOutBound_le_power_at
#print axioms memberOutBound_le_budget_at
#print axioms memberOutBound_rho_step_le_budget_at
#print axioms varrho_mul_L0_lower_at
#print axioms no_hit_le_inv_sq_at
end LambertDigits.Rates.Effective
