import LambertDigits.Rates.ExplicitPowerThresholds
import LambertDigits.Rates.ScalarCoverage

/-! # Explicit scalar thresholds for the coverage budget

`thm:rate`. All thresholds in this file are
literal terms. Their conclusions hold at every larger logarithmic mass.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Effective

/-- A threshold after which `C * log x` is dominated by `x ^ ε`. -/
def scaledLogThreshold (C ε : ℝ) : ℝ :=
  inversePowerThreshold (2 * C / ε) (ε / 2)

/-- A finite logarithm-versus-power estimate with its literal threshold. -/
theorem scaled_log_le_rpow_at {C ε x : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hx : scaledLogThreshold C ε ≤ x) : C * log x ≤ x ^ ε := by
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlog := log_pow_le_factorial_rpow hx1 (half_pos hε) 1
  have hlog' : log x ≤ (2 / ε) * x ^ (ε / 2) := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, rpow_neg_one, one_mul,
      inv_div] using hlog
  have hi := inverse_power_le_one_of_threshold (half_pos hε) hx
  have he : x ^ (-(ε / 2)) * x ^ ε = x ^ (ε / 2) := by
    rw [← rpow_add hx0]
    congr 1
    ring
  calc
    C * log x ≤ C * ((2 / ε) * x ^ (ε / 2)) := mul_le_mul_of_nonneg_left hlog' hC
    _ = (2 * C / ε) * x ^ (ε / 2) := by ring
    _ = ((2 * C / ε) * x ^ (-(ε / 2))) * x ^ ε := by rw [mul_assoc, he]
    _ ≤ 1 * x ^ ε := mul_le_mul_of_nonneg_right hi (rpow_nonneg hx0.le _)
    _ = _ := one_mul _

/-- A threshold making both the budget and its prescribed coefficient at most one half. -/
def weightedBudgetThreshold (C : ℝ) : ℝ :=
  inversePowerThreshold (4 * max 1 C / budgetExponent) (budgetExponent / 2)

/-- The budget has a finite inverse-power majorant, including its logarithm. -/
theorem budgetWeight_le_inverse_power_at {x : ℝ} (hx : 1 ≤ x) :
    budgetWeight x ≤ (2 / budgetExponent) * x ^ (-(budgetExponent / 2)) := by
  have hx0 : 0 < x := by linarith
  have hl := log_pow_le_factorial_rpow hx (half_pos budgetExponent_pos) 1
  have hl' : log x ≤ (2 / budgetExponent) * x ^ (budgetExponent / 2) := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, rpow_neg_one, one_mul,
      inv_div] using hl
  unfold budgetWeight
  calc
    x ^ (-budgetExponent) * log x ≤
        x ^ (-budgetExponent) * ((2 / budgetExponent) * x ^ (budgetExponent / 2)) :=
      mul_le_mul_of_nonneg_left hl' (rpow_nonneg hx0.le _)
    _ = (2 / budgetExponent) * x ^ (-(budgetExponent / 2)) := by
      rw [mul_left_comm, ← rpow_add hx0]
      congr 2
      ring

/-- All larger inputs satisfy the same budget smallness test. -/
theorem weighted_budget_le_half_at {C x : ℝ}
    (hx : weightedBudgetThreshold C ≤ x) :
    budgetWeight x ≤ (1 / 2 : ℝ) ∧ C * budgetWeight x ≤ (1 / 2 : ℝ) := by
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hW := budgetWeight_nonneg hx1
  have hupper := budgetWeight_le_inverse_power_at hx1
  have hmax : 0 ≤ max 1 C := by linarith [le_max_left (1 : ℝ) C]
  have hi := inverse_power_le_one_of_threshold (half_pos budgetExponent_pos) hx
  have hh := mul_le_mul_of_nonneg_left hupper hmax
  have hhalf : max 1 C * budgetWeight x ≤ (1 / 2 : ℝ) := by
    calc
      _ ≤ max 1 C * (2 / budgetExponent * x ^ (-(budgetExponent / 2))) := hh
      _ = (4 * max 1 C / budgetExponent * x ^ (-(budgetExponent / 2))) / 2 := by ring
      _ ≤ 1 / 2 := div_le_div_of_nonneg_right hi (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · exact (le_mul_of_one_le_left hW (le_max_left _ _)).trans hhalf
  · exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hW).trans hhalf

/-- A common numerical threshold for the height and mass comparisons. -/
def coverageGeometryNuThreshold : ℝ :=
  max (exp 1) (max (4 * log 3) (scaledLogThreshold 12 1))

/-- A common numerical threshold for the literal Euler product and dilation. -/
def coverageRoughnessNuThreshold : ℝ :=
  max ((202 : ℝ) ^ (1 / dilationExponent))
    (scaledLogThreshold 2 dilationExponent)

/-- The explicit logarithmic mass threshold for the gain and coverage rates. -/
def coverageNuThreshold (a : ℕ) (K κ C : ℝ) : ℝ :=
  max coverageGeometryNuThreshold
    (max coverageRoughnessNuThreshold (weightedBudgetThreshold (gainErrorConstant a K κ C)))

variable {a : ℕ}

/-- Finite cell geometry from the stated square-root height interval. -/
theorem coverage_geometry_at (d : MStarDataDiv a) (Y : ℕ)
    (hν : coverageGeometryNuThreshold ≤ nu d Y)
    (hHlo : sqrt (lambda d Y) / 3 ≤ (cellH d Y : ℝ))
    (hHhi : (cellH d Y : ℝ) ≤ sqrt (lambda d Y)) :
    1 ≤ cellH d Y ∧ nu d Y / 4 ≤ logCellH d Y ∧
      logCellH d Y ≤ nu d Y ∧ (nu d Y)^3 ≤ (cellH d Y : ℝ) ∧
        (nu d Y)^2 ≤ lambda d Y := by
  have hm := d.activeScale_pos (Y : ℝ)
  have hn := activeNu_pos d (Y : ℝ)
  have hνe : exp 1 ≤ nu d Y := (le_max_left _ _).trans hν
  have hν1 : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hνe
  have hlog : 4 * log 3 ≤ nu d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hscaled : scaledLogThreshold 12 1 ≤ nu d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hν)
  have hpoly := scaled_log_le_rpow_at (by norm_num : (0 : ℝ) ≤ 12)
    (by norm_num : (0 : ℝ) < 1) hscaled
  rw [rpow_one] at hpoly
  have hHpos : (0 : ℝ) < cellH d Y :=
    (div_pos (sqrt_pos.mpr hm) (by norm_num)).trans_le hHlo
  have hHnat : 1 ≤ cellH d Y := by
    have hh : 0 < cellH d Y := by exact_mod_cast hHpos
    omega
  have hlo := log_le_log (div_pos (sqrt_pos.mpr hm) (by norm_num)) hHlo
  rw [log_div (sqrt_pos.mpr hm).ne' (by norm_num), log_sqrt hm.le] at hlo
  have hhi := log_le_log hHpos hHhi
  rw [log_sqrt hm.le] at hhi
  have hlower : nu d Y / 4 ≤ logCellH d Y := by
    change nu d Y / 4 ≤ log (cellH d Y : ℝ)
    change log (lambda d Y) / 2 - log 3 ≤ log (cellH d Y : ℝ) at hlo
    change nu d Y / 2 - log 3 ≤ log (cellH d Y : ℝ) at hlo
    linarith
  have hupper : logCellH d Y ≤ nu d Y := by
    change log (cellH d Y : ℝ) ≤ nu d Y
    change log (cellH d Y : ℝ) ≤ nu d Y / 2 at hhi
    linarith
  refine ⟨hHnat, hlower, hupper, ?_, ?_⟩
  · have hh : log ((nu d Y)^3) ≤ log (cellH d Y : ℝ) := by
      rw [log_pow]
      norm_num only [Nat.cast_ofNat]
      change nu d Y / 4 ≤ log (cellH d Y : ℝ) at hlower
      linarith
    exact (log_le_log_iff (pow_pos hn _) hHpos).mp hh
  · have hh : log ((nu d Y)^2) ≤ log (lambda d Y) := by
      rw [log_pow]
      norm_num only [Nat.cast_ofNat]
      change 2 * log (nu d Y) ≤ nu d Y
      linarith [log_nonneg hν1]
    exact (log_le_log_iff (pow_pos hn _) hm).mp hh

/-- Finite roughness bounds for every logarithmic mass above one explicit threshold. -/
theorem coverage_roughness_at (d : MStarDataDiv a) (Y : ℕ)
    (hν1 : 1 ≤ nu d Y) (hν : coverageRoughnessNuThreshold ≤ nu d Y) :
    1 / (3 * (nu d Y)^dilationExponent) ≤ varrho d Y ∧
      varrho d Y ≤ 2 / (nu d Y)^dilationExponent ∧
        (nu d Y)^(2 * dilationExponent - 1) ≤ (D d Y : ℝ) ∧
          log (1 / varrho d Y) ≤ log 3 + log (nu d Y) := by
  have hn := activeNu_pos d (Y : ℝ)
  have hp := rpow_pos_of_pos hn dilationExponent
  have hroot : (202 : ℝ) ^ (1 / dilationExponent) ≤ nu d Y := (le_max_left _ _).trans hν
  have hpow : 202 ≤ (nu d Y)^dilationExponent := by
    have hh := rpow_le_rpow (by positivity : 0 ≤ (202 : ℝ)^(1/dilationExponent))
      hroot dilationExponent_pos.le
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 202),
      one_div_mul_cancel dilationExponent_pos.ne', rpow_one] at hh
    exact hh
  have hD1 : (1 : ℝ) ≤ D d Y := by exact_mod_cast D_pos d Y
  have hf := Nat.lt_floor_add_one (exp ((nu d Y)^dilationExponent))
  change exp ((nu d Y)^dilationExponent) < (D d Y : ℝ) + 1 at hf
  have hlog := log_le_log (exp_pos _) (show exp ((nu d Y)^dilationExponent) ≤
      2 * (D d Y : ℝ) by linarith)
  rw [log_exp, log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)] at hlog
  have hlogD : (nu d Y)^dilationExponent / 2 ≤ log (D d Y : ℝ) := by
    linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
  have hD16 : 16 ≤ D d Y := by
    apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    linarith [add_one_le_exp ((nu d Y)^dilationExponent)]
  have hprod := primeEulerProduct_le_three_log (by linarith : 100 ≤ log (D d Y : ℝ))
  rw [primeEulerProduct_eq_inv_varrho] at hprod
  have hbig := hprod.trans (mul_le_mul_of_nonneg_left (log_D_upper d Y) (by norm_num : (0 : ℝ) ≤ 3))
  have hlo : 1 / (3 * (nu d Y)^dilationExponent) ≤ varrho d Y := by
    have hbig' : 1 / varrho d Y ≤ 3 * (nu d Y)^dilationExponent := by
      simpa only [one_div] using hbig
    have hh := (div_le_iff₀ (varrho_pos d Y)).mp hbig'
    exact (div_le_iff₀ (by positivity : 0 < 3 * (nu d Y)^dilationExponent)).mpr (by nlinarith)
  have hm := (PrimeGapNormality.Prime.eulerProd_two_sided
    (show (16 : ℝ) ≤ D d Y by exact_mod_cast hD16)).2
  rw [PrimeGapNormality.Prime.eulerProd_coe_nat] at hm
  change varrho d Y ≤ 1 / log (D d Y : ℝ) at hm
  have hhi : varrho d Y ≤ 2 / (nu d Y)^dilationExponent := by
    apply hm.trans
    have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (half_pos hp) hlogD
    convert hh using 1 <;> ring
  have hscaled : scaledLogThreshold 2 dilationExponent ≤ nu d Y := (le_max_right _ _).trans hν
  have hlogν := scaled_log_le_rpow_at (by norm_num : (0 : ℝ) ≤ 2) dilationExponent_pos hscaled
  have hνD : nu d Y ≤ (D d Y : ℝ) :=
    (log_le_log_iff hn (Nat.cast_pos.mpr (D_pos d Y))).mp (by linarith)
  have hpD : (nu d Y)^(2 * dilationExponent - 1) ≤ (D d Y : ℝ) := by
    apply le_trans _ hνD
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hν1
      (show 2 * dilationExponent - 1 ≤ (1 : ℝ) by linarith [dilationExponent_bounds.2])
  have hinv := one_div_le_one_div_of_le
    (by positivity : 0 < 1 / (3 * (nu d Y)^dilationExponent)) hlo
  have hi : 1 / varrho d Y ≤ 3 * (nu d Y)^dilationExponent := by simpa using hinv
  have hh := log_le_log (one_div_pos.mpr (varrho_pos d Y)) hi
  rw [log_mul (by norm_num : (3 : ℝ) ≠ 0) hp.ne', log_rpow hn] at hh
  refine ⟨hlo, hhi, hpD, ?_⟩
  nlinarith [log_nonneg hν1, dilationExponent_bounds.2]

#print axioms scaled_log_le_rpow_at
#print axioms budgetWeight_le_inverse_power_at
#print axioms weighted_budget_le_half_at
#print axioms coverage_geometry_at
#print axioms coverage_roughness_at
end LambertDigits.Rates.Effective
