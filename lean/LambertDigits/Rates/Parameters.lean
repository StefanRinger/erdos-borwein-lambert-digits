import LambertDigits.Rates.ErdosExponent
import LambertDigits.Normality.Divergence.ActiveScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Optimized parameters for the quantitative argument

The definitions use the actual active reciprocal mass; no rate in the
ambient scale is assumed.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Rates

/-- The optimized exponent in the logarithm of the dilation cutoff. -/
def dilationExponent : ℝ := 1 / (1 + fordExponent)

/-- The exponent of the entropy error budget before the frame transfer. -/
def budgetExponent : ℝ := fordExponent / (1 + fordExponent)

/-- The corrected exponent of the entropy deficit. -/
def entropyExponent : ℝ := budgetExponent / 2

/-- The corrected exponent of absolute individual-word discrepancy. -/
def wordExponent : ℝ := budgetExponent / 3

theorem dilationExponent_bounds : (10 / 11 : ℝ) < dilationExponent ∧
    dilationExponent < 1 := by
  have hd := fordExponent_pos
  have hu := fordExponent_lt_one_tenth
  have hp : 0 < 1 + fordExponent := by positivity
  unfold dilationExponent
  constructor
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_one hp]
    linarith

theorem dilationExponent_pos : 0 < dilationExponent := by
  linarith [dilationExponent_bounds.1]

theorem budgetExponent_pos : 0 < budgetExponent := by
  unfold budgetExponent
  exact div_pos fordExponent_pos (by linarith [fordExponent_pos])

theorem budgetExponent_eq_one_sub : budgetExponent = 1 - dilationExponent := by
  have hp : 1 + fordExponent ≠ 0 := by linarith [fordExponent_pos]
  unfold budgetExponent dilationExponent
  field_simp
  <;> ring

theorem budgetExponent_eq_product : budgetExponent = dilationExponent * fordExponent := by
  unfold budgetExponent dilationExponent
  ring

theorem wordExponent_eq_probe :
    wordExponent = fordExponent / (3 * (1 + fordExponent)) := by
  unfold wordExponent budgetExponent
  rw [div_div]
  congr 1
  ring

theorem wordExponent_pos : 0 < wordExponent := by
  exact div_pos budgetExponent_pos (by norm_num)

theorem entropyExponent_pos : 0 < entropyExponent := by
  exact div_pos budgetExponent_pos (by norm_num)

theorem optimized_exponent_order :
    1 - 2 * dilationExponent < -budgetExponent ∧
      2 - 3 * dilationExponent < -budgetExponent ∧
        -dilationExponent < -budgetExponent := by
  rw [budgetExponent_eq_one_sub]
  have hb := dilationExponent_bounds.1
  constructor
  · linarith
  constructor <;> linarith

/-- The exact optimized budget weight, including its logarithmic loss. -/
def budgetWeight (ν : ℝ) : ℝ := ν ^ (-budgetExponent) * Real.log ν

/-- The corrected individual-word rate, including the endpoint logarithm. -/
def wordRate (ν : ℝ) : ℝ :=
  ν ^ (-wordExponent) * (Real.log ν) ^ (1 / 3 : ℝ)

/-- The corrected entropy-deficit rate. -/
def entropyRate (ν : ℝ) : ℝ :=
  ν ^ (-entropyExponent) * (Real.log ν) ^ (1 / 2 : ℝ)

/-- The logarithm of the actual active reciprocal mass. -/
def activeNu {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℝ) : ℝ :=
  Real.log (d.activeScale Y)

/-- The actual optimized integer dilation cutoff. -/
def optimizedDilation {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℝ) : ℕ :=
  ⌊Real.exp ((activeNu d Y) ^ dilationExponent)⌋₊

/-- The actual retained word length, unchanged by the optimized cutoff. -/
def optimizedWordLength {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℝ) : ℕ :=
  ⌊d.activeScale Y ^ (2 : ℕ)⌋₊

/-- The logarithmically enlarged bottom band of the optimized construction. -/
def optimizedBottomLength {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (K Y : ℝ) : ℕ :=
  ⌈K * (activeNu d Y) ^ dilationExponent * Real.log (activeNu d Y)⌉₊

theorem activeNu_pos {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℝ) :
    0 < activeNu d Y := by
  exact Real.log_pos (by linarith [d.activeScale_ge_two Y])

theorem activeNu_tendsto {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (activeNu d) atTop atTop :=
  Real.tendsto_log_atTop.comp d.activeScale_tendsto

theorem optimizedDilation_pos {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℝ) :
    0 < optimizedDilation d Y := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_exp (Real.rpow_nonneg (activeNu_pos d Y).le _)

theorem optimizedDilation_le_exp {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℝ) :
    (optimizedDilation d Y : ℝ) ≤ Real.exp ((activeNu d Y) ^ dilationExponent) :=
  Nat.floor_le (Real.exp_pos _).le

theorem optimizedDilation_tendsto {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (optimizedDilation d) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop dilationExponent_pos).comp (activeNu_tendsto d)))

theorem optimizedWordLength_eq {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℝ) :
    optimizedWordLength d Y = d.activeWordLength Y := rfl

theorem optimizedWordLength_tendsto {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (optimizedWordLength d) atTop atTop := d.activeWordLength_tendsto

theorem budgetWeight_nonneg {ν : ℝ} (hν : 1 ≤ ν) : 0 ≤ budgetWeight ν := by
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hν)

theorem wordRate_nonneg {ν : ℝ} (hν : 1 ≤ ν) : 0 ≤ wordRate ν := by
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (Real.log_nonneg hν) _)

end LambertDigits.Rates
