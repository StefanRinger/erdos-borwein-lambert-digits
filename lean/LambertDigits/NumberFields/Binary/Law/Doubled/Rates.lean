import LambertDigits.NumberFields.Binary.Law.DynamicMarkPeriod
import LambertDigits.NumberFields.Binary.Law.OriginalKernelUniform
import LambertDigits.NumberFields.Binary.Law.RationalPeriodicPoissonLimit

/-! # Twice the original low-frequency width

Case II. Every source scale, prime window and
arithmetic remainder is unchanged. Only the Fourier kernel width is doubled.
-/
noncomputable section
open Filter LambertDigits.Collision
open scoped Topology
namespace LambertDigits.NumberFields.Binary.Law.Doubled

def doubleWidth (X : ℝ) : ℝ := 2 * L₀ X

theorem doubleWidth_tendsto : Tendsto doubleWidth atTop atTop := by
  exact L₀_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)

theorem inv_doubleWidth_tendsto : Tendsto (fun X => (doubleWidth X)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp doubleWidth_tendsto

theorem w_div_doubleWidth_tendsto :
    Tendsto (fun X => (w X : ℝ) / doubleWidth X) atTop (𝓝 0) := by
  have h : Tendsto (fun X => ((w X : ℝ) / L₀ X) / 2) atTop (𝓝 0) := by
    simpa using w_div_L₀_tendsto.div_const 2
  apply h.congr'
  filter_upwards [] with X
  dsimp only [doubleWidth]
  ring

theorem w_div_doubleWidth_sq_tendsto :
    Tendsto (fun X => (w X : ℝ) / (doubleWidth X) ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun X => ((w X : ℝ) / (L₀ X)^2) / 4) atTop (𝓝 0) := by
    simpa using w_div_L₀_sq_tendsto.div_const 4
  apply h.congr'
  filter_upwards [] with X
  dsimp only [doubleWidth]
  ring

theorem H_mul_tauGlobalBeta_div_doubleWidth_tendsto :
    Tendsto (fun X => (H X : ℝ) * tauGlobalBeta X / doubleWidth X) atTop (𝓝 0) := by
  have h : Tendsto (fun X => ((H X : ℝ) * tauGlobalBeta X / L₀ X) / 2) atTop (𝓝 0) := by
    simpa using H_mul_tauGlobalBeta_div_L₀_tendsto.div_const 2
  apply h.congr'
  filter_upwards [] with X
  dsimp only [doubleWidth]
  ring

theorem doubleWidth_div_H_tendsto :
    Tendsto (fun X => doubleWidth X / (H X : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun X => 2 * (L₀ X / (H X : ℝ))) atTop (𝓝 0) := by
    simpa using L₀_div_H_tendsto.const_mul 2
  apply h.congr'
  filter_upwards [] with X
  dsimp only [doubleWidth]
  ring

theorem eventually_Cw_le_doubleWidth (C : ℕ) :
    ∀ᶠ X : ℝ in atTop, (C : ℝ) * w X ≤ doubleWidth X := by
  filter_upwards [LambertDigits.Additive.Model.eventually_Cw_le_L₀ C,
    L₀_tendsto.eventually_ge_atTop 0] with X h hL
  dsimp only [doubleWidth]
  linarith

theorem dynamicMarkErrorGapRate :
    Tendsto (fun X => (H X : ℝ) * LambertDigits.Binary.badTypeError (P X) (2 * P X) / doubleWidth X)
      atTop (𝓝 0) := by
  have h : Tendsto (fun X => ((H X : ℝ) * LambertDigits.Binary.badTypeError (P X) (2 * P X) / L₀ X) / 2)
      atTop (𝓝 0) := by
    simpa using LambertDigits.NumberFields.Binary.Law.dynamicMarkErrorGapRate.div_const 2
  apply h.congr'
  filter_upwards [] with X
  dsimp only [doubleWidth]
  ring

end LambertDigits.NumberFields.Binary.Law.Doubled
