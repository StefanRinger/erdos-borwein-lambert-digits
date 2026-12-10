import LambertDigits.MultiValue.Model.Exponential.AdaptiveAtomFactor

/-! # Exact multivalue information gain with an adaptive pivot

The parameter k is the stated real spacing,
including the rounded logarithmic term and (2 Theta + 3) L0. The proof
retains all rounding, exchange and nonpivot-alphabet costs.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

def gapArgument (κ : ℝ) (Y : ℕ) : ℝ :=
  log (1 / p.atomDelta κ Y) / log (p.base Y)
def gapRoundingError (κ : ℝ) (Y : ℕ) : ℝ :=
  (⌈p.gapArgument κ Y⌉₊ : ℝ) - p.gapArgument κ Y
/-- The exact real spacing.
-/
def atomK (κ : ℝ) (Y : ℕ) : ℝ :=
  (⌈p.gapArgument κ Y⌉₊ : ℝ) + (2 * p.totalWeight Y + 3) * L0 d Y
def blockStep (κ : ℝ) (Y : ℕ) : ℝ := p.atomK κ Y + L0 d Y
def stepLogError (κ : ℝ) (Y : ℕ) : ℝ :=
  p.gapRoundingError κ Y * log (p.base Y) +
    (2 * p.totalWeight Y + 4) * L0 d Y * log (p.base Y)

theorem gapArgument_eq (κ : ℝ) {Y : ℕ} (hH : 0 < p.cellH Y) :
    p.gapArgument κ Y = p.logCellH Y / (2 * κ * log (p.base Y)) := by
  unfold gapArgument atomDelta cellWidth logCellH
  rw [one_div, log_inv, log_rpow (Nat.cast_pos.mpr hH)]
  ring

theorem gapRoundingError_bounds_eventually {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ Y : ℕ in atTop,
      0 ≤ p.gapRoundingError κ Y ∧ p.gapRoundingError κ Y ≤ 1 := by
  filter_upwards [p.cellH_tendsto.eventually_ge_atTop 1] with Y hH
  have harg : 0 ≤ p.gapArgument κ Y := by
    rw [p.gapArgument_eq κ (by omega)]
    exact div_nonneg (log_nonneg (by exact_mod_cast hH))
      (mul_nonneg (by positivity) (p.log_base_pos Y).le)
  have hlo := Nat.le_ceil (p.gapArgument κ Y)
  have hhi := Nat.ceil_lt_add_one harg
  unfold gapRoundingError
  constructor <;> linarith

theorem atomK_nonneg (κ : ℝ) (Y : ℕ) : 0 ≤ p.atomK κ Y := by
  have ht := (p.totalWeight_bounds Y).1
  unfold atomK
  positivity

theorem blockStep_nonneg (κ : ℝ) (Y : ℕ) : 0 ≤ p.blockStep κ Y :=
  add_nonneg (p.atomK_nonneg κ Y) (Nat.cast_nonneg _)

/-- the numerical correction stays below one fixed
multiple of L0 plus a fixed constant, uniformly in the chosen class.
-/
theorem stepLogError_bounds_eventually {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ Y : ℕ in atTop, 0 ≤ p.stepLogError κ Y ∧
      p.stepLogError κ Y ≤ log d.K +
        ((2 * totalWeightBound d + 4) * log d.K) * L0 d Y := by
  filter_upwards [p.gapRoundingError_bounds_eventually hκ] with Y he
  have hl := p.log_base_bounds Y
  have ht := p.totalWeight_bounds Y
  have hlog := p.log_base_pos Y
  have hK : 0 ≤ log d.K := hlog.le.trans hl.2
  have hT : 0 ≤ totalWeightBound d := totalWeightBound_nonneg
  have hfirst : p.gapRoundingError κ Y * log (p.base Y) ≤ log d.K := by
    exact (mul_le_mul he.2 hl.2 hlog.le (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)
  have hcoef : 0 ≤ 2 * p.totalWeight Y + 4 := by linarith [ht.1]
  have hcoef' : 0 ≤ 2 * totalWeightBound d + 4 := by linarith
  have hL : (0 : ℝ) ≤ L0 d Y := Nat.cast_nonneg _
  have hsecond : (2 * p.totalWeight Y + 4) * L0 d Y * log (p.base Y) ≤
      (2 * totalWeightBound d + 4) * L0 d Y * log d.K := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [ht.2]) hL) hl.2
      hlog.le (mul_nonneg hcoef' hL)
  unfold stepLogError
  refine ⟨add_nonneg (mul_nonneg he.1 hlog.le)
    (mul_nonneg (mul_nonneg hcoef hL) hlog.le), ?_⟩
  nlinarith

theorem stepLogError_div_logCellH_tendsto_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun Y => p.stepLogError κ Y / p.logCellH Y) atTop (𝓝 0) := by
  have hc : Tendsto (fun Y => log d.K / p.logCellH Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop p.logCellH_tendsto
  have hu : Tendsto (fun Y => (log d.K +
      ((2 * totalWeightBound d + 4) * log d.K) * L0 d Y) / p.logCellH Y)
      atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, zero_add] using hc.add
      (p.L0_div_logCellH_tendsto_zero.const_mul ((2 * totalWeightBound d + 4) * log d.K))
  apply squeeze_zero' _ _ hu
  · filter_upwards [p.stepLogError_bounds_eventually hκ,
      p.logCellH_tendsto.eventually_ge_atTop 0] with Y he hH
    exact div_nonneg he.1 hH
  · filter_upwards [p.stepLogError_bounds_eventually hκ,
      p.logCellH_tendsto.eventually_ge_atTop 0] with Y he hH
    exact div_le_div_of_nonneg_right he.2 hH

/-- the literal real block spacing has precisely the
same leading logarithmic information as the atom factor.
-/
theorem blockStep_log_base_div_logCellH_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun Y => p.blockStep κ Y * log (p.base Y) / p.logCellH Y)
      atTop (𝓝 (1 / (2 * κ))) := by
  have hh := (p.stepLogError_div_logCellH_tendsto_zero hκ).const_add (1 / (2 * κ))
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [p.cellH_tendsto.eventually_gt_atTop 0,
    p.logCellH_tendsto.eventually_gt_atTop 0] with Y hH hlog
  simp only [blockStep, atomK, stepLogError, gapRoundingError]
  rw [p.gapArgument_eq κ hH]
  field_simp [hlog.ne', hκ.ne', (p.log_base_pos Y).ne']
  <;> ring

/-- the exact information gain tends to one,
including an adaptively changing base value and all multivalue costs.
-/
theorem gain_ratio_tendsto_one {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    Tendsto (fun Y => log (1 / p.atomTheta κ C Y) /
      (p.blockStep κ Y * log (p.base Y))) atTop (𝓝 1) := by
  have hs : (1 / (2 * κ) : ℝ) ≠ 0 := by positivity
  have hh := (p.log_inv_atomTheta_div_logCellH_tendsto κ hC).div
    (p.blockStep_log_base_div_logCellH_tendsto hκ) hs
  simp only [div_self hs] at hh
  apply hh.congr'
  filter_upwards [p.logCellH_tendsto.eventually_gt_atTop 0] with Y hH
  change (log (1 / p.atomTheta κ C Y) / p.logCellH Y) /
    ((p.blockStep κ Y * log (p.base Y)) / p.logCellH Y) = _
  rw [div_div_div_cancel_right₀ hH.ne']

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
