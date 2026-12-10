import LambertDigits.Probability.LogScalesMass
import LambertDigits.Probability.LogScalesGeometry

/-! The unchanged paper exponent windows give the finite shell contracts. -/
noncomputable section
open scoped BigOperators Classical Topology ENNReal
open MeasureTheory Set Filter Finset
namespace LambertDigits.Probability

/-- The paper normalization as an extended nonnegative integral.
Infinite integrals remain infinite; they are not erased by toReal. -/
def logScalesWindowMean (G : ℝ → ℝ) (X : ℝ) : ℝ≥0∞ :=
  (∫⁻ u in Set.Ioc (X ^ (3 / 5 : ℝ)) (X ^ (9 / 10 : ℝ)),
    ENNReal.ofReal (G u) ∂logScalesMass) / ENNReal.ofReal (Real.log X)

/-- Exactly the separate o_R(logX) assumptions for the fixed countable family. -/
def logScalesWindowSmall (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ R, Tendsto (logScalesWindowMean (F R)) atTop (𝓝 0)

/-- The actual average over a logarithmic shell. -/
def logShellMean (G : ℝ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  (∫⁻ u in logShell j, ENNReal.ofReal (G u) ∂logScalesMass) /
    ENNReal.ofReal (logShellWidth j)

/-- Conversion between the two normalizations, still exact for an infinite numerator. -/
theorem log_shell_mean_eq (G : ℝ → ℝ) (j : ℕ) :
    logShellMean G j =
      logScalesWindowMean G (logShellTestX j) * ENNReal.ofReal (10 / 3 : ℝ) := by
  have hL : 0 < Real.log (logShellTestX j) := by
    rw [log_shell_test_x_log]
    exact mul_pos (by norm_num) (log_shell_time_pos j)
  have hL0 := ENNReal.ofReal_ne_zero_iff.mpr hL
  have hratio : ENNReal.ofReal (Real.log (logShellTestX j)) /
      ENNReal.ofReal (logShellWidth j) = ENNReal.ofReal (10 / 3 : ℝ) := by
    rw [← ENNReal.ofReal_div_of_pos (log_shell_width_pos j), log_shell_test_x_log_div_width]
  unfold logShellMean logScalesWindowMean
  rw [log_shell_test_window, ← hratio]
  symm
  simp only [div_eq_mul_inv]
  calc
    _ = (∫⁻ u in logShell j, ENNReal.ofReal (G u) ∂logScalesMass) *
        ((ENNReal.ofReal (Real.log (logShellTestX j)))⁻¹ *
          ENNReal.ofReal (Real.log (logShellTestX j))) *
            (ENNReal.ofReal (logShellWidth j))⁻¹ := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hL0 ENNReal.ofReal_ne_top, mul_one]

/-- Every fixed site family has a vanishing shell average. -/
theorem log_shell_mean_tendsto {G : ℝ → ℝ}
    (hG : Tendsto (logScalesWindowMean G) atTop (𝓝 0)) :
    Tendsto (logShellMean G) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (10 / 3 : ℝ))
    (hG.comp log_shell_test_x_tendsto) (Or.inr ENNReal.ofReal_ne_top)
  simpa only [Function.comp_def, zero_mul, ← log_shell_mean_eq] using h

/-- The finite head of the countable test family, fixed in advance. -/
def logScalesHead (F : ℕ → ℝ → ℝ) (R : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range (R + 1), F i u

theorem log_scales_head_measurable {F : ℕ → ℝ → ℝ} (hF : ∀ i, Measurable (F i)) (R : ℕ) :
    Measurable (logScalesHead F R) :=
  Finset.measurable_sum _ (fun i _ => hF i)

theorem log_scales_head_nonneg {F : ℕ → ℝ → ℝ} (hF : ∀ i u, 0 ≤ F i u) (R : ℕ) (u : ℝ) :
    0 ≤ logScalesHead F R u := sum_nonneg (fun i _ => hF i u)

theorem log_scales_head_term_le {F : ℕ → ℝ → ℝ} (hF : ∀ i u, 0 ≤ F i u)
    {R i : ℕ} (hi : i ≤ R) (u : ℝ) : F i u ≤ logScalesHead F R u :=
  single_le_sum (fun j _ => hF j u) (mem_range.mpr (by omega))

theorem log_scales_head_mean {F : ℕ → ℝ → ℝ} (hF : ∀ i, Measurable (F i))
    (hF0 : ∀ i u, 0 ≤ F i u) (R j : ℕ) :
    logShellMean (logScalesHead F R) j =
      ∑ i ∈ range (R + 1), logShellMean (F i) j := by
  unfold logShellMean logScalesHead
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hF0 i _)]
  rw [lintegral_finsetSum _ (fun i _ => (hF i).ennreal_ofReal)]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Every fixed finite head has a vanishing average, without an integrability assumption. -/
theorem log_scales_head_tendsto {F : ℕ → ℝ → ℝ} (hF : ∀ i, Measurable (F i))
    (hF0 : ∀ i u, 0 ≤ F i u) (hklein : logScalesWindowSmall F) (R : ℕ) :
    Tendsto (logShellMean (logScalesHead F R)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (range (R + 1)) (fun i _ => log_shell_mean_tendsto (hklein i))
  simpa only [sum_const_zero, ← log_scales_head_mean hF hF0] using h

/-- The exact finite contract for discrete diagonal selection. -/
theorem log_scales_head_eventually {F : ℕ → ℝ → ℝ} (hF : ∀ i, Measurable (F i))
    (hF0 : ∀ i u, 0 ≤ F i u) (hklein : logScalesWindowSmall F) (R : ℕ) :
    ∀ᶠ j in atTop,
      (∫⁻ u in logShell j, ENNReal.ofReal (logScalesHead F R u) ∂logScalesMass) ≤
        ENNReal.ofReal (logShellWidth j / (((R + 1 : ℕ) : ℝ) ^ 2)) := by
  have hε : (0 : ℝ) < 1 / (((R + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have h := (log_scales_head_tendsto hF hF0 hklein R).eventually
    (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hε))
  filter_upwards [h] with j hj
  have hw : ENNReal.ofReal (logShellWidth j) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (log_shell_width_pos j)
  have hh := (ENNReal.div_le_iff hw ENNReal.ofReal_ne_top).mp hj.le
  rw [← ENNReal.ofReal_mul hε.le] at hh
  convert hh using 1
  congr 1
  ring

#print axioms log_shell_mean_eq
#print axioms log_scales_head_eventually
end LambertDigits.Probability
