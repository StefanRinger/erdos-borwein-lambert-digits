import LambertDigits.Pisot.Parry.ParryMass
import LambertDigits.Digits.Laws.Phases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Elementary Fourier decay of the actual Parry measure

Each interval in Parry's defining series has a uniformly bounded exponential
antiderivative. Summation of the geometric weights and the lower bound one
for the normalization denominator give a quantitative inverse-frequency
bound. No Riemann--Lebesgue theorem or ergodic assumption is used.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace LambertDigits.Pisot.Parry

/-- The elementary antiderivative of the project's phase character on an
actual half-open interval. -/
theorem integral_phaseChar_Ico {ξ a : ℝ} (hξ : ξ ≠ 0) (ha : 0 ≤ a) :
    (∫ x in Set.Ico (0 : ℝ) a, LambertDigits.Digits.Laws.phaseChar (ξ * x)) =
      (LambertDigits.Digits.Laws.phaseChar (ξ * a) - 1) /
        (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) := by
  let c : ℂ := Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    apply mul_ne_zero Complex.I_ne_zero
    exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
      Real.pi_ne_zero) hξ
  have hphase (x : ℝ) : LambertDigits.Digits.Laws.phaseChar (ξ * x) = Complex.exp (c * x) := by
    unfold LambertDigits.Digits.Laws.phaseChar
    congr 1
    dsimp [c]
    push_cast
    ring
  simp_rw [hphase]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
    integral_exp_mul_complex hc]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rfl

/-- Uniform in the endpoint: an interval contributes at most the reciprocal
of pi times the absolute frequency. -/
theorem norm_integral_phaseChar_Ico_le {ξ a : ℝ} (hξ : ξ ≠ 0) (ha : 0 ≤ a) :
    ‖∫ x in Set.Ico (0 : ℝ) a, LambertDigits.Digits.Laws.phaseChar (ξ * x)‖ ≤
      1 / (Real.pi * |ξ|) := by
  rw [integral_phaseChar_Ico hξ ha, norm_div]
  have hden : ‖Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)‖ =
      2 * Real.pi * |ξ| := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos]
  rw [hden]
  calc
    _ ≤ 2 / (2 * Real.pi * |ξ|) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ‖LambertDigits.Digits.Laws.phaseChar (ξ * a)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by norm_num
    _ = _ := by
      field_simp [Real.pi_ne_zero, (abs_pos.mpr hξ).ne']

/-- The unnormalized Parry formula already has an explicit Fourier bound. -/
theorem norm_integral_phaseChar_parryRawMeasure_le {β ξ : ℝ}
    (hβ : 1 < β) (hξ : ξ ≠ 0) :
    ‖∫ x, LambertDigits.Digits.Laws.phaseChar (ξ * x) ∂LambertDigits.Pisot.Geometry.parryRawMeasure β‖ ≤
      (1 - β⁻¹)⁻¹ * (1 / (Real.pi * |ξ|)) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  letI : IsFiniteMeasure (LambertDigits.Pisot.Geometry.parryRawMeasure β) :=
    ⟨LambertDigits.Pisot.Geometry.parryRawMeasure_univ_lt_top hβ⟩
  have hint : Integrable (fun x : ℝ => LambertDigits.Digits.Laws.phaseChar (ξ * x))
      (LambertDigits.Pisot.Geometry.parryRawMeasure β) :=
    Integrable.of_bound
      (LambertDigits.Digits.Laws.continuous_phaseChar.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (LambertDigits.Digits.Laws.norm_phaseChar (ξ * x)).le)
  have hs : HasSum (fun n : ℕ =>
      ∫ x, LambertDigits.Digits.Laws.phaseChar (ξ * x) ∂
        (ENNReal.ofReal ((β ^ n)⁻¹) •
          volume.restrict (Set.Ico (0 : ℝ) ((LambertDigits.Pisot.Geometry.betaMap β)^[n] 1))))
      (∫ x, LambertDigits.Digits.Laws.phaseChar (ξ * x) ∂LambertDigits.Pisot.Geometry.parryRawMeasure β) :=
    hasSum_integral_measure hint
  have hw : HasSum (fun n : ℕ => (β ^ n)⁻¹ * (1 / (Real.pi * |ξ|)))
      ((1 - β⁻¹)⁻¹ * (1 / (Real.pi * |ξ|))) := by
    simpa only [inv_pow] using
      (hasSum_geometric_of_lt_one (inv_nonneg.mpr hβ0.le)
        (inv_lt_one_of_one_lt₀ hβ)).mul_right (1 / (Real.pi * |ξ|))
  apply hs.norm_le_of_bounded hw
  intro n
  have hwn : 0 ≤ (β ^ n)⁻¹ := inv_nonneg.mpr (pow_pos hβ0 n).le
  rw [integral_smul_measure, norm_smul, Real.norm_eq_abs,
    ENNReal.toReal_ofReal hwn, abs_of_nonneg hwn]
  exact mul_le_mul_of_nonneg_left
    (norm_integral_phaseChar_Ico_le hξ (LambertDigits.Pisot.Geometry.betaMap_iterate_one_mem_Icc β n).1) hwn

/-- A finite, positive constant depending only on the base. -/
def parryFourierConstant (β : ℝ) : ℝ := (1 - β⁻¹)⁻¹ / Real.pi

theorem parryFourierConstant_pos {β : ℝ} (hβ : 1 < β) :
    0 < parryFourierConstant β := by
  exact div_pos (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hβ))) Real.pi_pos

/-- Quantitative elementary Fourier decay for the unchanged Parry measure. -/
theorem norm_integral_phaseChar_parryMeasure_le {β ξ : ℝ}
    (hβ : 1 < β) (hξ : ξ ≠ 0) :
    ‖∫ x, LambertDigits.Digits.Laws.phaseChar (ξ * x) ∂LambertDigits.Pisot.Geometry.parryMeasure β‖ ≤
      parryFourierConstant β / |ξ| := by
  have hscale : ((LambertDigits.Pisot.Geometry.parryRawMeasure β Set.univ)⁻¹).toReal ≤ 1 := by
    apply ENNReal.toReal_le_of_le_ofReal zero_le_one
    simpa only [ENNReal.ofReal_one] using
      ENNReal.inv_le_one.mpr (LambertDigits.Pisot.Geometry.one_le_parryRawMeasure_univ β)
  rw [LambertDigits.Pisot.Geometry.parryMeasure, integral_smul_measure, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ ≤ ‖∫ x, LambertDigits.Digits.Laws.phaseChar (ξ * x) ∂LambertDigits.Pisot.Geometry.parryRawMeasure β‖ := by
      calc
        _ ≤ 1 * ‖∫ x, LambertDigits.Digits.Laws.phaseChar (ξ * x) ∂LambertDigits.Pisot.Geometry.parryRawMeasure β‖ :=
          mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
        _ = _ := one_mul _
    _ ≤ (1 - β⁻¹)⁻¹ * (1 / (Real.pi * |ξ|)) :=
      norm_integral_phaseChar_parryRawMeasure_le hβ hξ
    _ = _ := by
      simp only [parryFourierConstant, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

/-- The Fourier integrals occurring in the Pisot window argument vanish as
the expanding frequency tends to infinity. -/
theorem tendsto_integral_phaseChar_parryMeasure_pow {β : ℝ}
    (hβ : 1 < β) (γ : ℝ) (hγ : γ ≠ 0) :
    Tendsto (fun L : ℕ =>
      ∫ x, LambertDigits.Digits.Laws.phaseChar ((β ^ L * γ) * x) ∂LambertDigits.Pisot.Geometry.parryMeasure β)
      atTop (𝓝 0) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hinv : Tendsto (fun L : ℕ => (β ^ L)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hβ0.le) (inv_lt_one_of_one_lt₀ hβ)
  apply squeeze_zero_norm' (Filter.Eventually.of_forall fun L => ?_)
    (show Tendsto (fun L : ℕ =>
        (parryFourierConstant β / |γ|) * (β ^ L)⁻¹) atTop (𝓝 0) from
      by simpa only [mul_zero] using
        (tendsto_const_nhds (x := parryFourierConstant β / |γ|)).mul hinv)
  calc
    _ ≤ parryFourierConstant β / |β ^ L * γ| :=
      norm_integral_phaseChar_parryMeasure_le hβ
        (mul_ne_zero (pow_pos hβ0 L).ne' hγ)
    _ = _ := by
      rw [abs_mul, abs_of_pos (pow_pos hβ0 L)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.integral_phaseChar_Ico
#print axioms LambertDigits.Pisot.Parry.norm_integral_phaseChar_parryMeasure_le
#print axioms LambertDigits.Pisot.Parry.tendsto_integral_phaseChar_parryMeasure_pow
