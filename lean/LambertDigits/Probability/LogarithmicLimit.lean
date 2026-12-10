import LambertDigits.Probability.LogarithmicBoundary
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From the logarithmic scale average to harmonic counting frequency

The finite boundary error is divided by log X only after the exact
integral identity. The statement holds for every bounded real or complex
sequence and, more generally, for values in a real Banach space.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open MeasureTheory Filter
namespace LambertDigits.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The logarithmic average of the length-normalized scale statistic. -/
def scalesLogMean (a : ℕ → E) (X : ℝ) : E :=
  (Real.log X)⁻¹ • ∫ u in Set.Ioc (1 : ℝ) X, u⁻¹ • scalesMean a u

/-- Harmonic counting frequency, normalized by the natural logarithm. -/
def harmonicFrequency (a : ℕ → E) (X : ℝ) : E :=
  (Real.log X)⁻¹ • scalesLogSum a X

/-- The normalized difference tends to zero for every bounded sequence. -/
theorem scales_log_harmonic_difference (a : ℕ → E) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ m, ‖a m‖ ≤ B) :
    Tendsto (fun X => harmonicFrequency a X - scalesLogMean a X) atTop (𝓝 0) := by
  have hbound : ∀ᶠ X : ℝ in atTop,
      ‖harmonicFrequency a X - scalesLogMean a X‖ ≤ 3 * B / Real.log X := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    rw [harmonicFrequency, scalesLogMean, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hlog, norm_sub_rev]
    calc
      _ ≤ (Real.log X)⁻¹ * (3 * B) :=
        mul_le_mul_of_nonneg_left (scales_log_transfer_error a hB ha (by linarith))
          (inv_nonneg.mpr hlog.le)
      _ = _ := by ring
  have hzero : Tendsto (fun X : ℝ => 3 * B / Real.log X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := 3 * B)).mul
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have hnorm : Tendsto (fun X => ‖harmonicFrequency a X - scalesLogMean a X‖)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound hzero
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- The transfer step of Corollary once logarithmic mean convergence
is established. The good-scale theorem is a separate input.
-/
theorem logarithmic_frequency_of_scale_mean (a : ℕ → E) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ m, ‖a m‖ ≤ B) (b : E)
    (hmittel : Tendsto (scalesLogMean a) atTop (𝓝 b)) :
    Tendsto (harmonicFrequency a) atTop (𝓝 b) := by
  have h := (scales_log_harmonic_difference a hB ha).add hmittel
  simpa only [sub_add_cancel, zero_add] using h

#print axioms scales_log_harmonic_difference
#print axioms logarithmic_frequency_of_scale_mean

end LambertDigits.Probability
