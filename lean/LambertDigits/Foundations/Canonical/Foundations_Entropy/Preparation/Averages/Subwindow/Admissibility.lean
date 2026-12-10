import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.EntropyRate
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.FrequencyBudget

/-!
# Eventual admissibility of the polynomial parameters

With horizon `H₀=D²`, the scaled moderate far remainder is at most
`s₀ sqrt V/B^D`, which tends to zero. All scalar parameter conditions and the
quantitative entropy rate therefore hold for sufficiently large `D`, before
the sample cutoff is selected.
-/

open Filter Real
open scoped Topology

namespace LambertDigits.Averages

/-- The scaled moderate far-error budget with the simplified choice `k=D`.
-/
noncomputable def subwindowModerateBudget (B A : ℕ) (Cvar M : ℝ) (D : ℕ) : ℝ :=
  (subwindowGridBase B D : ℝ) * sqrt (subwindowVariance A Cvar M D) / (B : ℝ) ^ D

/-- The moderate budget has a fixed quadratic-over-geometric majorant.
-/
theorem subwindowModerateBudget_le {B : ℕ} (hB : 2 ≤ B) (A : ℕ) {Cvar M : ℝ}
    (hC : 0 ≤ Cvar) (hM : 0 ≤ M) {D : ℕ} (hD : 2 ≤ D) (hlog : 1 ≤ log (D : ℝ)) :
    subwindowModerateBudget B A Cvar M D ≤
      (subwindowVarianceCoefficient A Cvar M + 1) * (D : ℝ) ^ 2 / (B : ℝ) ^ D := by
  have hC0 := subwindowVarianceCoefficient_nonneg (M := M) A hC
  have hV0 : 0 ≤ subwindowVariance A Cvar M D := remainderVarianceBudget_nonneg hC hD
    (ten_le_subwindowPrimeCutoff (by omega) hM)
  have hV := subwindowVariance_le_log A hC hM (by omega : 1 ≤ D) hlog
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hs : sqrt (subwindowVariance A Cvar M D) ≤ subwindowVariance A Cvar M D + 1 := by
    apply sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hlogD : log (D : ℝ) ≤ D := log_le_self (by positivity)
  have hroot : sqrt (subwindowVariance A Cvar M D) ≤
      (subwindowVarianceCoefficient A Cvar M + 1) * D := by
    nlinarith [mul_le_mul_of_nonneg_left hlogD hC0]
  have hs₀ : (subwindowGridBase B D : ℝ) ≤ D := by
    exact_mod_cast subwindowGridBase_le (B := B) (D := D) (by omega)
  unfold subwindowModerateBudget
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := mul_le_mul hs₀ hroot (sqrt_nonneg _) (by positivity : (0 : ℝ) ≤ D)
  nlinarith

/-- The scaled far-error budget tends to zero as `D` grows. Thus `H₀=D²`
provides the same eventual `1/20` margin as the logarithmic horizon in the
paper, while retaining the final deficit rate.
-/
theorem tendsto_subwindowModerateBudget {B : ℕ} (hB : 2 ≤ B) (A : ℕ)
    {Cvar M : ℝ} (hC : 0 ≤ Cvar) (hM : 0 ≤ M) :
    Tendsto (subwindowModerateBudget B A Cvar M) atTop (𝓝 0) := by
  have hpow : Tendsto (fun D : ℕ => (D : ℝ) ^ 2 / (B : ℝ) ^ D) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 (by exact_mod_cast (by omega : 1 < B))
  have hlim := hpow.const_mul (subwindowVarianceCoefficient A Cvar M + 1)
  simp only [mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · exact Filter.Eventually.of_forall fun D => by unfold subwindowModerateBudget; positivity
  · filter_upwards [eventually_ge_atTop 2,
      tendsto_log_natCast_atTop.eventually_ge_atTop 1] with D hD hlog
    simpa only [mul_div_assoc] using subwindowModerateBudget_le hB A hC hM hD hlog

/-- All scalar assumptions of the chosen sub-window proof hold eventually,
with thresholds independent of `L`, `N`, the residue and the function itself
once its prime bound is fixed.
-/
theorem eventually_subwindow_admissible {B : ℕ} (hB : 2 ≤ B) (A : ℕ)
    {Cvar M : ℝ} (hC : 0 ≤ Cvar) (hM : 0 ≤ M) :
    ∀ᶠ D : ℕ in atTop, 4 ≤ D ∧ 1 ≤ subwindowLength B D ∧ 0 < subwindowSize B D ∧
      2 * log (subwindowGridBase B D : ℕ) + 4 ≤ D ∧
      subwindowModerateBudget B A Cvar M D ≤ 1 / 20 := by
  have hsmall := (tendsto_subwindowModerateBudget hB A hC hM).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
  filter_upwards [eventually_subwindow_fejer_admissible B, eventually_ge_atTop (B ^ 2),
    tendsto_log_natCast_atTop.eventually_ge_atTop 1, hsmall] with D hfejer hBD hlog hfar
  have hD : 2 ≤ D := by omega
  have hℓ : 1 ≤ subwindowLength B D := (by omega : 1 ≤ 2).trans
    (le_subwindowLength hB hBD)
  exact ⟨hfejer.1, hℓ, subwindowSize_pos hB hD hℓ hlog, hfejer.2, hfar.le⟩

end LambertDigits.Averages
