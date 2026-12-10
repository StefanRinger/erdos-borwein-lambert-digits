import LambertDigits.Probability.LogScalesPaper
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Exact logarithmic substitution
Positive logarithmic measure
is invariant under a fixed positive scaling. -/
noncomputable section
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology Classical ENNReal
namespace LambertDigits.Collision

/-- Exact logarithmic measure invariance on a scaled interval.
This form uses extended nonnegative integrals and requires no prior
integrability hypothesis. -/
theorem lintegral_log_mul {G : ℝ → ℝ} (hG : Measurable G)
    (hG0 : ∀ u, 0 ≤ G u) {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    (∫⁻ y in Set.Ioc a b, ENNReal.ofReal (G (c * y)) ∂LambertDigits.Probability.logScalesMass) =
      ∫⁻ u in Set.Ioc (c * a) (c * b), ENNReal.ofReal (G u) ∂LambertDigits.Probability.logScalesMass := by
  have hGc : Measurable (fun y : ℝ => G (c * y)) :=
    hG.comp (measurable_const.mul measurable_id)
  rw [LambertDigits.Probability.log_scales_mass_lintegral_volume hGc (fun y => hG0 _) measurableSet_Ioc,
    LambertDigits.Probability.log_scales_mass_lintegral_volume hG hG0 measurableSet_Ioc]
  have heq (y : ℝ) : ENNReal.ofReal (G (c * y) / y) =
      ENNReal.ofReal c * ENNReal.ofReal (G (c * y) / (c * y)) := by
    rw [← ENNReal.ofReal_mul hc.le]
    congr 1
    by_cases hy : y = 0
    · simp [hy]
    · field_simp [hc.ne', hy]
  simp_rw [heq]
  have hgm : Measurable (fun y : ℝ => ENNReal.ofReal (G (c * y) / (c * y))) :=
    (hG.div measurable_id).ennreal_ofReal.comp (measurable_const.mul measurable_id)
  rw [lintegral_const_mul _ hgm]
  have hpre : (fun y : ℝ => c * y) ⁻¹' Set.Ioc (c * a) (c * b) = Set.Ioc a b := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ioc, mul_lt_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc]
  have hsub := setLIntegral_map (μ := (volume : Measure ℝ))
    (g := fun y : ℝ => c * y) (f := fun u : ℝ => ENNReal.ofReal (G u / u))
    (s := Set.Ioc (c * a) (c * b)) measurableSet_Ioc
    (hG.div measurable_id).ennreal_ofReal (measurable_const.mul measurable_id)
  rw [Real.map_volume_mul_left hc.ne', setLIntegral_smul_measure, hpre] at hsub
  rw [← hsub, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc.le,
    abs_of_pos (inv_pos.mpr hc), mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

end LambertDigits.Collision
