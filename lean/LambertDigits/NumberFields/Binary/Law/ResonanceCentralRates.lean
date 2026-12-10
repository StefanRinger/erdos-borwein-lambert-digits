import LambertDigits.NumberFields.Galois.ResonanceRates
import LambertDigits.NumberFields.Binary.Law.ResonanceArithmetic
import LambertDigits.NumberFields.Binary.Law.DataSourceTail
import LambertDigits.Additive.Model.TameParameters

/-! # Vanishing boundaries and Poisson losses of the source field -/
noncomputable section
open Filter LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Arithmetic.Model.PaperParameter
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- A single fixed enlarged margin accommodates the true small exponent,
all active Poisson reads below the original cut, and the capped upper rest. -/
theorem eventually_central_margin {r C : ℕ} (hr : 0 < r) (hC : 2 * (t * DataSourceModel.bound d) ≤ C) :
    ∀ᶠ Y : ℝ in atTop,
      (t * DataSourceModel.bound d) * poissonTailCut Y + (t * DataSourceModel.bound d + C) * w Y + d.initialExponent ≤
        r * LambertDigits.Additive.Model.TameParameters.x0 C Y := by
  have hsmall : Tendsto (fun Y : ℝ =>
      (((t * DataSourceModel.bound d : ℕ) : ℝ) * x0 Y + ((t * DataSourceModel.bound d + C : ℕ) : ℝ) * w Y + d.initialExponent) / lambda Y)
      atTop (𝓝 (16 * ((t * DataSourceModel.bound d : ℕ) : ℝ))) := by
    have hx := (LambertDigits.Additive.Model.TameParameters.x0_div_lambda_tendsto 1).const_mul ((t * DataSourceModel.bound d : ℕ) : ℝ)
    have hw := w_div_lambda_tendsto.const_mul ((t * DataSourceModel.bound d + C : ℕ) : ℝ)
    have ha := lambda_tendsto.const_div_atTop (d.initialExponent : ℝ)
    convert (hx.add hw).add ha using 1
    · funext Y
      rw [LambertDigits.Additive.Model.TameParameters.x0_one]
      ring
    · norm_num [LambertDigits.Additive.Model.TameParameters.K]
      ring
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    (tendsto_order.mp hsmall).2 (16 * ((t * DataSourceModel.bound d : ℕ) : ℝ) + 8) (by linarith)] with Y hlam hbound
  have hn := (div_lt_iff₀ hlam).mp hbound
  push_cast at hn
  have hcut : (poissonTailCut Y : ℝ) ≤ x0 Y := by
    exact_mod_cast (Nat.sub_le (x0 Y) (2 * w Y))
  have hx : (LambertDigits.Additive.Model.TameParameters.K C : ℝ) * lambda Y ≤
      LambertDigits.Additive.Model.TameParameters.x0 C Y := Nat.le_ceil _
  have hCr : 2 * ((t * DataSourceModel.bound d : ℕ) : ℝ) ≤ C := by exact_mod_cast hC
  have hmargin : (((t * DataSourceModel.bound d) * poissonTailCut Y + (t * DataSourceModel.bound d + C) * w Y + d.initialExponent : ℕ) : ℝ) ≤
      LambertDigits.Additive.Model.TameParameters.x0 C Y := by
    push_cast
    have hread := mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg (t * DataSourceModel.bound d) : (0 : ℝ) ≤ (t * DataSourceModel.bound d : ℕ))
    simp only [LambertDigits.Additive.Model.TameParameters.K, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hx
    have hscale := mul_le_mul_of_nonneg_right (by linarith : 16 * ((t * DataSourceModel.bound d : ℕ) : ℝ) + 8 ≤ 8 * (C : ℝ) + 8) hlam.le
    push_cast at hread hscale
    linarith
  have hnat : (t * DataSourceModel.bound d) * poissonTailCut Y + (t * DataSourceModel.bound d + C) * w Y + d.initialExponent ≤
      LambertDigits.Additive.Model.TameParameters.x0 C Y := by exact_mod_cast hmargin
  exact hnat.trans (by nlinarith)

/-- The original full-prime tail bound also dominates the active model tail. -/
theorem activeTail_tendsto :
    Tendsto (fun Y : ℝ => Real.exp (ActiveSourceModel.mean d.factors.P₀ Y) /
      (2 : ℝ) ^ poissonTailCut Y) atTop (𝓝 0) := by
  exact squeeze_zero (fun _ => by positivity)
    (fun Y => ActiveSourceModel.tail_le_full _ Y _) poissonTailRate_tendsto

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Losing both end margins removes an asymptotically negligible fraction
of the original sources, uniformly over their dilation labels. -/
theorem centralLength_ratio_tendsto (C : ℕ) :
    Tendsto (fun Y : ℝ => ((ell Y - 2 * LambertDigits.Additive.Model.TameParameters.x0 C Y : ℕ) : ℝ) /
      LambertDigits.Additive.Model.TameParameters.LPrime C Y) atTop (𝓝 1) := by
  have hx := LambertDigits.Additive.Model.TameParameters.x0_div_ell_tendsto C
  have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hx.const_mul 2)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hx) (by norm_num)
  simp only [mul_zero, sub_zero, add_zero, div_one] at hh
  apply hh.congr'
  filter_upwards [(tendsto_order.mp hx).2 (1 / 2) (by norm_num),
    ell_tendsto.eventually_ge_atTop 1] with Y hsmall hell
  have he : (0 : ℝ) < ell Y := by exact_mod_cast hell
  have hsmall' : 2 * (LambertDigits.Additive.Model.TameParameters.x0 C Y : ℝ) < ell Y := by
    have := (div_lt_iff₀ he).mp hsmall
    linarith
  have hn : 2 * LambertDigits.Additive.Model.TameParameters.x0 C Y ≤ ell Y := by exact_mod_cast hsmall'.le
  change (1 - 2 * ((LambertDigits.Additive.Model.TameParameters.x0 C Y : ℝ) / ell Y)) /
    (1 + (LambertDigits.Additive.Model.TameParameters.x0 C Y : ℝ) / ell Y) = _
  rw [Nat.cast_sub hn]
  simp only [Nat.cast_mul, Nat.cast_ofNat, LambertDigits.Additive.Model.TameParameters.LPrime, Nat.cast_add]
  have hden : (ell Y : ℝ) + LambertDigits.Additive.Model.TameParameters.x0 C Y ≠ 0 := by positivity
  field_simp [he.ne', hden]
  <;> ring

#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.eventually_central_margin
#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.activeTail_tendsto
#print axioms centralLength_ratio_tendsto
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
