import LambertDigits.Foundations.Analytic.RealFrameOrderBasics
import Mathlib.NumberTheory.Chebyshev

/-! The exact L-star exponential bound in the corresponding statement, with the printed constant six.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: par:orders, the literal frame modulus has log equal to psi plus theta.
-/
theorem frameModulusLogEqChebyshev (D : ℕ) :
    log (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) = Chebyshev.psi D + Chebyshev.theta D := by
  change log ((Nat.lcmUpto D * primorial D : ℕ) : ℝ) = _
  rw [Nat.cast_mul, log_mul (by exact_mod_cast (LambertDigits.Arithmetic.Model.divisor_modulus_pos D).ne')
    (by exact_mod_cast (primorial_pos D).ne')]
  rw [Chebyshev.psi_eq_log_lcmUpto, Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]

/-- Paper: par:orders, the true L-star is eventually at most exp(6D).
-/
theorem frameModulusLeExpSixEventually :
    ∀ᶠ D : ℕ in atTop, (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ exp (6 * (D : ℝ)) := by
  have hsmall : Tendsto (fun D : ℕ => log (D : ℝ) / sqrt (D : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Real.sqrt_eq_rpow, Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop (1 : ℝ)
        (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
  have hfour : log (4 : ℝ) ≤ 2 := by
    have htwo := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have he : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]
      norm_num
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with D hD hratio
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hs : 0 < sqrt (D : ℝ) := sqrt_pos.mpr (by linarith)
  have hlog := (div_le_iff₀ hs).mp hratio
  have hprod := mul_le_mul_of_nonneg_left hlog hs.le
  have hp := Chebyshev.psi_le hd
  have ht := Chebyshev.theta_le_log4_mul_x (by positivity : (0 : ℝ) ≤ D)
  have h4 := mul_le_mul_of_nonneg_right hfour (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  have hbound : log (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ 6 * (D : ℝ) := by
    rw [frameModulusLogEqChebyshev]
    nlinarith [sq_sqrt (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  calc
    (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) = exp (log (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ)) :=
      (exp_log (by exact_mod_cast LambertDigits.Foundations.Entropy.framework_modulus_pos D)).symm
    _ ≤ _ := exp_le_exp.mpr hbound

namespace RealCoverage

/-- Paper: par:orders, exp(6D) itself satisfies the eighth-power bound on the real sample.
-/
theorem expSixDilationLeSampleEventually (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hupper : ∀ᶠ Y : ℝ in atTop, scale Y ≤ 2 * log (log Y)) :
    ∀ᶠ Y : ℝ in atTop,
      exp (6 * (dilation scale Y : ℝ)) ≤
        ((dilation scale Y : ℝ) * Y) ^ (1 / 8 : ℝ) := by
  have hsmall : Tendsto (fun Y : ℝ => log (log Y) / log Y) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  filter_upwards [dilationLeQuarterScaleEventually scale hscale, hupper,
    hscale.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℝ),
    hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 96)]
      with Y hD hscaleY hs hY hsmallY
  have hd : (1 : ℝ) ≤ dilation scale Y := by exact_mod_cast dilationPos scale Y
  have hN : 0 < (dilation scale Y : ℝ) * Y := by positivity
  have hNY : Y ≤ (dilation scale Y : ℝ) * Y := by nlinarith
  have hlogs := log_le_log (by linarith : 0 < Y) hNY
  have hll := (div_le_iff₀ (log_pos hY)).mp hsmallY
  rw [Real.rpow_def_of_pos hN]
  apply exp_le_exp.mpr
  nlinarith

/-- Paper: par:orders, the complete literal L-star <= exp(6D) <= N^(1/8) chain.
-/
theorem frameModulusOrdersEventually (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hupper : ∀ᶠ Y : ℝ in atTop, scale Y ≤ 2 * log (log Y)) :
    ∀ᶠ Y : ℝ in atTop,
      (LambertDigits.Foundations.Entropy.frameworkModulus (dilation scale Y) : ℝ) ≤ exp (6 * (dilation scale Y : ℝ)) ∧
      exp (6 * (dilation scale Y : ℝ)) ≤ ((dilation scale Y : ℝ) * Y) ^ (1 / 8 : ℝ) := by
  filter_upwards [(dilationTendsto scale hscale).eventually frameModulusLeExpSixEventually,
    expSixDilationLeSampleEventually scale hscale hupper] with Y hfirst hsecond
  exact ⟨hfirst, hsecond⟩

end RealCoverage
end LambertDigits.Foundations.Analytic
