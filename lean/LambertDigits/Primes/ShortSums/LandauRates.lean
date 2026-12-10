import LambertDigits.Primes.ShortSums.LocalGrowth

/-!
# The fixed scales and the vanishing Landau error budget

Purely real calculations. No zero-free or growth component is assumed
in this file.
-/

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Primes.ShortSums

theorem width_div_radius {X : ℝ} (hX : 1 < X) :
    width X / landauRadius X =
      (1 / 1000 : ℝ) * (Real.log X) ^ (-(1 / 24 : ℝ)) := by
  have hL := Real.log_pos hX
  rw [width, landauRadius, mul_div_assoc, ← Real.rpow_sub hL]
  norm_num

theorem width_le_radius_div {X : ℝ} (hL : 1 ≤ Real.log X) :
    width X ≤ landauRadius X / 1000 := by
  have hpow : (Real.log X) ^ (-(17 / 24 : ℝ)) ≤
      (Real.log X) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  unfold width landauRadius
  linarith

theorem width_tendsto_zero : Tendsto width atTop (𝓝 0) := by
  change Tendsto (fun X : ℝ => (1 / 1000 : ℝ) * (Real.log X) ^ (-(17 / 24 : ℝ))) atTop (𝓝 0)
  simpa only [Function.comp_def, mul_zero] using
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 17 / 24 by norm_num)).comp
      Real.tendsto_log_atTop).const_mul (1 / 1000 : ℝ)

theorem landauRadius_tendsto_zero : Tendsto landauRadius atTop (𝓝 0) := by
  change Tendsto (fun X : ℝ => (Real.log X) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0)
  simpa only [Function.comp_def] using
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp
      Real.tendsto_log_atTop

theorem loglog_div_log_rpow_tendsto_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun X : ℝ => Real.log (Real.log X) / (Real.log X) ^ r)
      atTop (𝓝 0) := by
  exact (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp
    Real.tendsto_log_atTop

/-- The complete error budget from the two Landau applications
and the zeta pole remainder vanishes. C and P may be arbitrary fixed real numbers. -/
theorem landauBudget_tendsto_zero (C P : ℝ) :
    Tendsto (fun X : ℝ => width X *
      (5 * (6 * C * Real.log (Real.log X) / landauRadius X) + 3 * P))
      atTop (𝓝 0) := by
  have ht := ((loglog_div_log_rpow_tendsto_zero
    (show (0 : ℝ) < 1 / 24 by norm_num)).const_mul (30 * C / 1000)).add
      (width_tendsto_zero.const_mul (3 * P))
  apply (show Tendsto (fun X : ℝ =>
      (30 * C / 1000) * (Real.log (Real.log X) / (Real.log X) ^ (1 / 24 : ℝ)) +
        3 * P * width X) atTop (𝓝 0) by simpa using ht).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  symm
  have hratio := width_div_radius hX
  rw [Real.rpow_neg (Real.log_pos hX).le] at hratio
  calc
    _ = 30 * C * Real.log (Real.log X) * (width X / landauRadius X) +
        3 * P * width X := by ring
    _ = _ := by rw [hratio]; ring

theorem eventually_landauBudget (C P : ℝ) :
    ∀ᶠ X : ℝ in atTop, width X *
      (5 * (6 * C * Real.log (Real.log X) / landauRadius X) + 3 * P) < 1 / 14 :=
  (landauBudget_tendsto_zero C P).eventually_lt_const (by norm_num)

/-- A coarse Euler-product norm bound at the center fits into exp(2λ). -/
theorem principal_majorant_le_exp {X : ℝ} (hL : 1000 ≤ Real.log X) :
    1 + 1 / (7 * width X) ≤ Real.exp (2 * Real.log (Real.log X)) := by
  have hL1 : 1 ≤ Real.log X := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have hinv : 1 / width X = 1000 * (Real.log X) ^ (17 / 24 : ℝ) := by
    rw [width, Real.rpow_neg hL0.le]
    simp [one_div, mul_inv_rev, mul_comm]
  have hp := Real.rpow_le_self_of_one_le hL1
    (show (17 / 24 : ℝ) ≤ 1 by norm_num)
  have heq : 1 / (7 * width X) = (1 / width X) / 7 := by ring
  rw [heq, hinv]
  have hlow : 1 + 1000 * (Real.log X) ^ (17 / 24 : ℝ) / 7 ≤
      (Real.log X) ^ (2 : ℕ) := by nlinarith [sq_nonneg (Real.log X - 1000)]
  calc
    _ ≤ (Real.log X) ^ (2 : ℕ) := hlow
    _ = _ := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hL0]

#print axioms landauBudget_tendsto_zero
#print axioms principal_majorant_le_exp
end LambertDigits.Primes.ShortSums
