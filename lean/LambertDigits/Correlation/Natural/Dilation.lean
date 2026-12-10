import LambertDigits.Correlation.Natural.Collision
import LambertDigits.Foundations.Canonical.Collision.ScalesIntegral

/-!
# Full dilation averages without selecting good scales

Every source argument lies between Y and 2Y. An ordinary limit therefore
transfers immediately to the full finite average. Neither regularity of D
nor logarithmic diagonalization is needed.
-/

noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical Topology

namespace LambertDigits.Correlation.Natural

/-- The full average absolute deviation is bounded by every majorant
on the half-line from Y. This is the supremum estimate in the relevant section.
-/
theorem dilation_mean_abs_le {G : ℝ → ℝ} {Y B : ℝ}
    (hY : 0 ≤ Y) (hG : ∀ u : ℝ, Y ≤ u → |G u| ≤ B) :
    |dilationMean G Y| ≤ B := by
  have hcard : 0 < (LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card := by
    apply card_pos.mpr
    exact ⟨LambertDigits.Arithmetic.Model.PaperParameter.D Y, mem_Ioc.mpr
      ⟨Nat.div_lt_self (LambertDigits.Arithmetic.Model.PaperParameter.D_pos Y) (by decide), le_rfl⟩⟩
  have hcardR : (0 : ℝ) < (LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card := by exact_mod_cast hcard
  have hterm (d : ℕ) (hd : d ∈ LambertDigits.Arithmetic.Model.PaperArray.fullWords Y) :
      |G ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y / d)| ≤ B := by
    have hf := full_dilation_factor hd
    apply hG
    calc
      Y = 1 * Y := by ring
      _ ≤ ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) / d) * Y :=
        mul_le_mul_of_nonneg_right hf.2.1 hY
      _ = _ := by ring
  unfold dilationMean
  rw [abs_div, abs_of_pos hcardR]
  apply (div_le_iff₀ hcardR).mpr
  calc
    _ ≤ ∑ d ∈ LambertDigits.Arithmetic.Model.PaperArray.fullWords Y,
        |G ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y / d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ LambertDigits.Arithmetic.Model.PaperArray.fullWords Y, B := sum_le_sum hterm
    _ = _ := by simp [mul_comm]

/-- Ordinary convergence suffices for the full dilation average. -/
theorem dilation_mean_tendsto_zero {G : ℝ → ℝ}
    (hG : Tendsto G atTop (𝓝 0)) :
    Tendsto (dilationMean G) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨U, hU⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 hG) (ε / 2) (by positivity))
  filter_upwards [eventually_ge_atTop U, eventually_ge_atTop (0 : ℝ)] with Y hYU hY
  have hb : |dilationMean G Y| ≤ ε / 2 :=
    dilation_mean_abs_le hY (fun u hu => by
      simpa only [Real.dist_eq, sub_zero] using (hU u (hYU.trans hu)).le)
  simpa only [Real.dist_eq, sub_zero] using hb.trans_lt (half_lt_self hε)

/-- The unmarked absolute deviation before dilation averaging. -/
theorem absolute_minus_tendsto_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto absoluteMinus atTop (𝓝 0) := by
  change Tendsto (fun u : ℝ => |LambertDigits.Arithmetic.Model.Cminus u - 1 / 2|) atTop (𝓝 0)
  simpa only [sub_self, abs_zero] using
    ((minus_collision_from_theorem_as hAS).sub_const (1 / 2)).abs

theorem minus_dilation_mean_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto (dilationMean absoluteMinus) atTop (𝓝 0) :=
  dilation_mean_tendsto_zero (absolute_minus_tendsto_from_theorem_as hAS)

theorem tau_dilation_mean_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R : ℕ) (hR : 1 ≤ R) :
    Tendsto (dilationMean (absoluteTau LambertDigits.Digits.Laws.elementaryMarkDensity R))
      atTop (𝓝 0) :=
  dilation_mean_tendsto_zero (g_tendsto_from_theorem_as hAS R hR)

/-- The actual positive excess of the minus model vanishes on all scales. -/
theorem excess_minus_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0) :=
  squeeze_zero excess_minus_nonneg excess_minus_le_absolute
    (minus_dilation_mean_from_theorem_as hAS)

/-- The actual marked positive excess Ex_R vanishes on all scales. -/
theorem excess_tau_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R : ℕ) (hR : 1 ≤ R) :
    Tendsto (LambertDigits.Sieve.Shared.excessTau LambertDigits.Digits.Laws.elementaryMarkDensity R)
      atTop (𝓝 0) :=
  squeeze_zero (excess_tau_nonneg LambertDigits.Digits.Laws.elementaryMarkDensity R)
    (excess_tau_le_absolute LambertDigits.Digits.Laws.elementaryMarkDensity R)
    (tau_dilation_mean_from_theorem_as hAS R hR)

#print axioms dilation_mean_abs_le
#print axioms dilation_mean_tendsto_zero
#print axioms minus_dilation_mean_from_theorem_as
#print axioms tau_dilation_mean_from_theorem_as
#print axioms excess_minus_from_theorem_as
#print axioms excess_tau_from_theorem_as

end LambertDigits.Correlation.Natural
