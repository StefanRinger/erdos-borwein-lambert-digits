import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A linear majorant from dyadic increments

This general finite step pays for the prefix remainder in the cumulative
EPS pair asymptotic. It contains no arithmetic input.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Correlation.Natural

/-- A monotone cumulative count with eventually linear dyadic increments
is itself eventually bounded linearly. -/
theorem linear_majorant_from_dyadic_increments (F : ℝ → ℝ)
    (hmono : Monotone F)
    (hinc : ∀ᶠ u : ℝ in atTop, F (2 * u) - F u ≤ u) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → F x ≤ C * x := by
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp hinc
  let U : ℝ := max 1 u₀
  let C : ℝ := max 1 (F U / U)
  have hU1 : 1 ≤ U := le_max_left _ _
  have hU : 0 < U := zero_lt_one.trans_le hU1
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC : 0 < C := zero_lt_one.trans_le hC1
  have hbase : F U ≤ C * U :=
    (div_le_iff₀ hU).mp (le_max_right 1 (F U / U))
  have hp (n : ℕ) : F ((2 : ℝ) ^ n * U) ≤ C * ((2 : ℝ) ^ n * U) := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using hbase
    | succ n ih =>
      have hn : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hscale : U ≤ (2 : ℝ) ^ n * U := by nlinarith
      have hh := hu₀ ((2 : ℝ) ^ n * U) ((le_max_right 1 u₀).trans hscale)
      have hnonneg : 0 ≤ (2 : ℝ) ^ n * U := by positivity
      have hfactor : (2 : ℝ) ^ n * U ≤ C * ((2 : ℝ) ^ n * U) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 hnonneg
      have heq : (2 : ℝ) ^ (n + 1) * U = 2 * ((2 : ℝ) ^ n * U) := by
        rw [pow_succ]
        ring
      rw [heq]
      nlinarith only [hh, ih, hfactor]
  refine ⟨2 * C, by positivity, U, hU1, ?_⟩
  intro x hx
  have hratio : (1 : ℝ) ≤ x / U := (le_div_iff₀ hU).mpr (by simpa using hx)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
  have hlo : (2 : ℝ) ^ n * U ≤ x := (le_div_iff₀ hU).mp hn
  have hhi : x ≤ (2 : ℝ) ^ (n + 1) * U := ((div_lt_iff₀ hU).mp hn').le
  have htwo : (2 : ℝ) ^ (n + 1) * U ≤ 2 * x := by
    rw [pow_succ]
    nlinarith only [hlo]
  calc
    F x ≤ F ((2 : ℝ) ^ (n + 1) * U) := hmono hhi
    _ ≤ C * ((2 : ℝ) ^ (n + 1) * U) := hp (n + 1)
    _ ≤ C * (2 * x) := mul_le_mul_of_nonneg_left htwo hC.le
    _ = (2 * C) * x := by ring

#print axioms linear_majorant_from_dyadic_increments

end LambertDigits.Correlation.Natural
