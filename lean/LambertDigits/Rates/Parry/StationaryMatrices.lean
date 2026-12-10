import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic

/-!
# Stationary finite matrices for quantitative Parry mixing

The rank-one projection and residual stochastic kernel.
-/

noncomputable section
open Finset Matrix
open scoped Classical

namespace LambertDigits.Rates.Parry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stationary rank-one matrix. -/
def stationaryMatrix (π : ι → ℝ) : Matrix ι ι ℝ := fun _ j => π j

/-- The literal residual matrix after a stationary minorization. -/
def residualMatrix (P : Matrix ι ι ℝ) (π : ι → ℝ) (m : ℕ) (ε : ℝ) : Matrix ι ι ℝ :=
  fun i j => ((P ^ m) i j - ε * π j) / (1 - ε)

/-- A stationary row remains stationary under every matrix power. -/
theorem stationary_pow {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hstat : π ᵥ* P = π) (m : ℕ) : π ᵥ* P ^ m = π := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hstat]

/-- Every stochastic row fixes the stationary projection on the right. -/
theorem mul_stationaryMatrix {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    (π : ι → ℝ) : P * stationaryMatrix π = stationaryMatrix π := by
  ext i j
  simp only [Matrix.mul_apply, stationaryMatrix, ← sum_mul,
    sum_row_of_mem_rowStochastic hP, one_mul]

/-- Stationarity fixes the projection on the left. -/
theorem stationaryMatrix_mul {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hstat : π ᵥ* P = π) : stationaryMatrix π * P = stationaryMatrix π := by
  ext i j
  exact congrFun hstat j

/-- A normalized stationary projection is idempotent. -/
theorem stationaryMatrix_idempotent {π : ι → ℝ} (hπ : ∑ i, π i = 1) :
    stationaryMatrix π * stationaryMatrix π = stationaryMatrix π := by
  ext i j
  simp only [Matrix.mul_apply, stationaryMatrix, ← sum_mul, hπ, one_mul]

/-- the residual matrix is stochastic. -/
theorem residualMatrix_stochastic {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hπ : ∑ i, π i = 1) {m : ℕ} {ε : ℝ}
    (hε : ε < 1) (hminor : ∀ i j, ε * π j ≤ (P ^ m) i j) :
    residualMatrix P π m ε ∈ rowStochastic ℝ ι := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => div_nonneg (sub_nonneg.mpr (hminor i j)) (by linarith), ?_⟩
  intro i
  simp only [residualMatrix, ← sum_div, sum_sub_distrib, ← mul_sum, hπ, mul_one,
    sum_row_of_mem_rowStochastic ((rowStochastic ℝ ι).pow_mem hP m)]
  exact div_self (by linarith)

/-- the residual matrix has the same
stationary probability row. -/
theorem residualMatrix_stationary {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : ∑ i, π i = 1) (hstat : π ᵥ* P = π) {m : ℕ} {ε : ℝ}
    (hε : ε < 1) : π ᵥ* residualMatrix P π m ε = π := by
  ext j
  have hm := congrFun (stationary_pow hstat m) j
  change (∑ i, π i * (P ^ m) i j) = π j at hm
  simp only [Matrix.vecMul, dotProduct, residualMatrix, ← mul_div_assoc,
    mul_sub, ← sum_div, sum_sub_distrib, ← sum_mul, hm, hπ, one_mul]
  apply (div_eq_iff (by linarith : 1 - ε ≠ 0)).mpr
  ring

/-- The stationary minorization decomposes the original positive power
without changing any matrix entry. -/
theorem power_eq_stationary_residual {P : Matrix ι ι ℝ} (π : ι → ℝ)
    (m : ℕ) {ε : ℝ} (hε : ε < 1) :
    P ^ m = ε • stationaryMatrix π + (1 - ε) • residualMatrix P π m ε := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    stationaryMatrix, residualMatrix]
  field_simp [show 1 - ε ≠ 0 by linarith]
  <;> ring

end LambertDigits.Rates.Parry

#print axioms LambertDigits.Rates.Parry.residualMatrix_stochastic
#print axioms LambertDigits.Rates.Parry.residualMatrix_stationary
#print axioms LambertDigits.Rates.Parry.power_eq_stationary_residual
