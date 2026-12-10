import LambertDigits.NumberFields.Binary.TwistedIdeals.ActualPrefix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The actual residue mean is the actual summatory mean -/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]

theorem twistedIdealPrefix_div_tendsto (q : ℕ) (hq : 0 < q) (χ : ZMod q → ℝ)
    (hχ : ∀ z, |χ z| ≤ 1) :
    Tendsto (fun N : ℕ => twistedIdealPrefix K q χ N / N) atTop
      (𝓝 (twistedIdealMainCoefficient K q χ)) := by
  obtain ⟨C, hC, hbound⟩ := twistedIdealPrefix_with_main_term K
  have hInv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun N : ℕ => (N : ℝ) ^ (idealBoundaryExponent K - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def] using (tendsto_rpow_neg_atTop
      (sub_pos.mpr (idealBoundaryExponent_lt_one K))).comp tendsto_natCast_atTop_atTop
  have hMajor : Tendsto (fun N : ℕ => C * ((q : ℝ) ^ Module.finrank ℚ K * (N : ℝ)⁻¹ +
      q * (N : ℝ) ^ (idealBoundaryExponent K - 1))) atTop (𝓝 0) := by
    simpa using ((hInv.const_mul ((q : ℝ) ^ Module.finrank ℚ K)).add
      (hPow.const_mul (q : ℝ))).const_mul C
  have hZero : Tendsto (fun N : ℕ => twistedIdealPrefix K q χ N / N -
      twistedIdealMainCoefficient K q χ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hMajor
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.norm_eq_abs, show twistedIdealPrefix K q χ N / N -
      twistedIdealMainCoefficient K q χ =
      (twistedIdealPrefix K q χ N - twistedIdealMainCoefficient K q χ * N) / N by
        field_simp, abs_div, abs_of_pos hNr]
    have hh := div_le_div_of_nonneg_right (hbound q hq χ hχ N hN) hNr.le
    convert hh using 1
    rw [Real.rpow_sub hNr, Real.rpow_one]
    ring
  have hh := hZero.add_const (twistedIdealMainCoefficient K q χ)
  simpa only [sub_add_cancel, zero_add] using hh

end LambertDigits.NumberFields.Binary.TwistedIdeals
