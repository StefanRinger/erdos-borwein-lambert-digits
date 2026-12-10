import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.NearField
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform geometric tail budgets

The near-field horizon is chosen as `W+Dk`; later `k=D` gives `H₀=D²`.
The remaining moderate shifts cost at most `sqrt V / B^k`. The remote shifts
have a summable quadratic majorant independent of the progression and `N`,
whose selected tail tends to zero by Tannery's theorem.
-/

open Finset Filter Real
open scoped Topology

namespace LambertDigits.Averages

/-- The tail of the positive base weights starts with the exact factor `B^-k`
(Proposition, moderate far field).
-/
theorem tsum_ge_baseWeight {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    (∑' j : ℕ, if k ≤ j then 1 / (B : ℝ) ^ (j + 1) else 0) =
      1 / (B : ℝ) ^ k * (1 / ((B : ℝ) - 1)) := by
  have hs := summable_select (fun j : ℕ => 1 / (B : ℝ) ^ (j + 1))
    (summable_one_div_base_pow hB) (fun j => k ≤ j)
  have h := hs.sum_add_tsum_nat_add k
  have hzero : (∑ j ∈ range k, if k ≤ j then 1 / (B : ℝ) ^ (j + 1) else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp only [not_le.mpr (mem_range.mp hj), ↓reduceIte]
  rw [hzero, zero_add] at h
  rw [← h, ← tsum_one_div_base_pow hB, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [if_pos (Nat.le_add_left k j), show j + k + 1 = k + (j + 1) by omega, pow_add]
  ring

/-- The positive base-weight tail is at most `B^-k` for `B≥2`.
-/
theorem tsum_ge_baseWeight_le {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    (∑' j : ℕ, if k ≤ j then 1 / (B : ℝ) ^ (j + 1) else 0) ≤ 1 / (B : ℝ) ^ k := by
  rw [tsum_ge_baseWeight hB]
  have hb : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hden : 1 / ((B : ℝ) - 1) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < (B : ℝ) - 1)]
    linarith
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hden
    (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ) ^ k)

/-- Every fixed power of the tail index is summable against the positive
base weights (Proposition, remote majorant).
-/
theorem summable_pow_div_base_pow {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ k / (B : ℝ) ^ (j + 1)) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hr : ‖(B : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hb
  have h := (summable_pow_mul_geometric_of_norm_lt_one k hr)
  refine ((summable_nat_add_iff 1).mpr h).congr fun j => ?_
  rw [inv_pow, div_eq_mul_inv]

/-- An `N`-independent quadratic majorant for remote centered remainder costs.
-/
noncomputable def remoteMajorant (B W D : ℕ) (M : ℝ) (j : ℕ) : ℝ :=
  4 * M * (200 * ((W : ℝ) + D * (j + 1 : ℕ)) ^ 2 +
    ((W : ℝ) + D * (j + 1 : ℕ))) / (B : ℝ) ^ (j + 1)

/-- The remote majorant is nonnegative for a nonnegative prime bound.
-/
theorem remoteMajorant_nonneg (B W D : ℕ) {M : ℝ} (hM : 0 ≤ M) (j : ℕ) :
    0 ≤ remoteMajorant B W D M j := by
  unfold remoteMajorant
  positivity

/-- The remote majorant is summable for every fixed window and dilation range.
-/
theorem summable_remoteMajorant {B : ℕ} (hB : 2 ≤ B) (W D : ℕ) (M : ℝ) :
    Summable (remoteMajorant B W D M) := by
  have h₂ := (summable_pow_div_base_pow hB 2).mul_left (800 * M * (D : ℝ) ^ 2)
  have h₁ := (summable_pow_div_base_pow hB 1).mul_left
    (1600 * M * W * D + 4 * M * D)
  have h₀ := (summable_one_div_base_pow hB).mul_left (800 * M * (W : ℝ) ^ 2 + 4 * M * W)
  refine ((h₂.add h₁).add h₀).congr fun j => ?_
  dsimp only [remoteMajorant]
  simp only [pow_one]
  ring

/-- Uniform remote-tail budget, independent of the residue class and corner.
-/
noncomputable def remoteTailBudget (B W D : ℕ) (M N : ℝ) : ℝ :=
  ∑' j : ℕ, if sqrt N / 10 < (W : ℝ) + D * (j + 1 : ℕ) then
    remoteMajorant B W D M j else 0

/-- The remote-tail budget tends to zero with `N`, uniformly over all residue
classes, corners, and admissible arithmetic functions.
-/
theorem tendsto_remoteTailBudget {B : ℕ} (hB : 2 ≤ B) (W D : ℕ)
    {M : ℝ} (hM : 0 ≤ M) : Tendsto (remoteTailBudget B W D M) atTop (𝓝 0) := by
  have ht (j : ℕ) : Tendsto (fun N : ℝ =>
      if sqrt N / 10 < (W : ℝ) + D * (j + 1 : ℕ) then
        remoteMajorant B W D M j else 0) atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_sqrt_atTop.eventually_ge_atTop
      (10 * ((W : ℝ) + D * (j + 1 : ℕ))))] with N hN
    have hnot : ¬ sqrt N / 10 < (W : ℝ) + D * (j + 1 : ℕ) := by linarith
    simp only [hnot, ↓reduceIte]
  have h := tendsto_tsum_of_dominated_convergence (summable_remoteMajorant hB W D M) ht
    (Filter.Eventually.of_forall fun N j => by
      split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (remoteMajorant_nonneg B W D hM j),
        remoteMajorant_nonneg B W D hM j])
  change Tendsto (fun N : ℝ => ∑' j : ℕ,
    if sqrt N / 10 < (W : ℝ) + D * (j + 1 : ℕ) then
      remoteMajorant B W D M j else 0) atTop (𝓝 0)
  simpa only [tsum_zero] using h

end LambertDigits.Averages
