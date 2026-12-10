import LambertDigits.Rates.Pisot.Arithmetic.RecoveryMoment
import LambertDigits.Rates.TailProbability

/-! # Explicit spectral cutoff bounds for optimized Pisot recovery -/
noncomputable section
open Filter Finset Real LambertDigits.Normality.Divergence LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ}

/-- The optimized padding absorbs the prescribed spectral decay exponent. -/
theorem recoveryPadding_exp_decay (d : MStarDataDiv a) {padding δ : ℝ}
    (hδ : 0 < δ) (hcut : 4 ≤ padding * (d.tailExponent * δ)) (Y : ℕ) :
    exp (-((multiplicativeH d padding Y + 1 : ℕ) : ℝ) *
      (d.tailExponent * δ)) ≤ exp (-4 * multiplicativeLambda d padding Y) := by
  have hηδ : 0 < d.tailExponent*δ := mul_pos d.tailExponent_pos hδ
  have hceil : padding*multiplicativeLambda d padding Y ≤ (multiplicativeH d padding Y : ℝ) :=
    Nat.le_ceil _
  have hmass := (d.activeScale_pos (Y : ℝ)).le
  have h1 := mul_le_mul_of_nonneg_right hceil hηδ.le
  have h2 := mul_le_mul_of_nonneg_right hcut hmass
  apply exp_le_exp.mpr
  push_cast
  nlinarith

theorem recoveryPadding_forward_decay (d : MStarDataDiv a) {padding β : ℝ}
    (hβ : 1 < β) (hcut : 4 ≤ padding*(d.tailExponent*log β)) (Y : ℕ) :
    ((β ^ d.tailExponent)⁻¹) ^ (multiplicativeH d padding Y + 1) ≤
      exp (-4 * multiplicativeLambda d padding Y) := by
  rw [rpow_def_of_pos (zero_lt_one.trans hβ), ← exp_neg, ← exp_nat_mul]
  convert recoveryPadding_exp_decay d (log_pos hβ) hcut Y using 1 <;> congr 1 <;> ring

theorem recoveryPadding_backward_decay (d : MStarDataDiv a) {padding ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcut : 4 ≤ padding*(d.tailExponent*(-log ρ))) (Y : ℕ) :
    (ρ ^ d.tailExponent) ^ (multiplicativeH d padding Y + 1) ≤
      exp (-4 * multiplicativeLambda d padding Y) := by
  rw [rpow_def_of_pos hρ0, ← exp_nat_mul]
  convert recoveryPadding_exp_decay d (neg_pos.mpr (log_neg hρ0 hρ1)) hcut Y using 1 <;>
    congr 1 <;> ring

/-- The genuine source moment loses only one polynomial factor in λ. -/
theorem recovery_source_moment_upper (d : MStarDataDiv a) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ Y : ℕ in atTop,
      activePisotMoment d C (LambertDigits.Rates.Arithmetic.N d Y) (LambertDigits.Rates.Arithmetic.D d Y) ≤
        (C*exp (1/2)) * LambertDigits.Rates.Arithmetic.lambda d Y *
          exp (LambertDigits.Rates.Arithmetic.lambda d Y/2) := by
  filter_upwards [LambertDigits.Rates.Arithmetic.D_le_lambda_eventually d,
    LambertDigits.Rates.Arithmetic.activeMass_four_N_le_eventually d] with Y hD hA
  have he : exp (d.activeScale (4*(LambertDigits.Rates.Arithmetic.N d Y : ℝ))/2) ≤
      exp (1/2)*exp (LambertDigits.Rates.Arithmetic.lambda d Y/2) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    change LambertDigits.Normality.Divergence.activeMass d.P₀ (4*(LambertDigits.Rates.Arithmetic.N d Y : ℝ))/2 ≤ _
    linarith
  have hmass := (d.activeScale_pos (Y : ℝ)).le
  unfold activePisotMoment
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hD hC) he
    (exp_pos _).le (by positivity)
  nlinarith

/-- After multiplication by exp(3λ), each near spectral contribution
still tends to zero at the optimized cutoff. -/
theorem recovery_near_scaled_tendsto (d : MStarDataDiv a) {C r padding : ℝ}
    (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcut : ∀ Y : ℕ, r^(multiplicativeH d padding Y+1) ≤
      exp (-4*multiplicativeLambda d padding Y)) :
    Tendsto (fun Y : ℕ =>
      (activePisotMoment d C (multiplicativeN d padding Y) (multiplicativeD d padding Y) *
        r^(multiplicativeH d padding Y+1)/(1-r)) *
          exp (3*multiplicativeLambda d padding Y)) atTop (𝓝 0) := by
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1/2)
    (by norm_num)).const_mul (C*exp (1/2)/(1-r))).comp (LambertDigits.Rates.Arithmetic.lambda_tendsto d)
  simp only [mul_zero,rpow_one] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall (fun Y => by unfold activePisotMoment; positivity)
  · filter_upwards [recovery_source_moment_upper d hC] with Y hm
    have hmass := (d.activeScale_pos (Y : ℝ)).le
    have hprod := mul_le_mul hm (hcut Y) (pow_nonneg hr0 _) (by positivity)
    have hb := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hprod (sub_pos.mpr hr1).le)
      (exp_pos (3*multiplicativeLambda d padding Y)).le
    apply hb.trans_eq
    have hexp : exp (LambertDigits.Rates.Arithmetic.lambda d Y/2)*
        exp (-4*LambertDigits.Rates.Arithmetic.lambda d Y)*exp (3*LambertDigits.Rates.Arithmetic.lambda d Y) =
        exp (-(1/2:ℝ)*LambertDigits.Rates.Arithmetic.lambda d Y) := by
      rw [← exp_add,← exp_add]
      congr 1
      ring
    change _ = (C*exp (1/2)/(1-r)) *
      (LambertDigits.Rates.Arithmetic.lambda d Y * exp (-(1/2:ℝ)*LambertDigits.Rates.Arithmetic.lambda d Y))
    calc
      _ = (C*exp (1/2)/(1-r)) * LambertDigits.Rates.Arithmetic.lambda d Y *
          (exp (LambertDigits.Rates.Arithmetic.lambda d Y/2)*exp (-4*LambertDigits.Rates.Arithmetic.lambda d Y)*
            exp (3*LambertDigits.Rates.Arithmetic.lambda d Y)) := by ring
      _ = _ := by rw [hexp]; ring

end LambertDigits.Rates.Pisot.Arithmetic
