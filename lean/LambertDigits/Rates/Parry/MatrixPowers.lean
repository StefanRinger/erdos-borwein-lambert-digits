import LambertDigits.Rates.Parry.Minorization

/-! # Exact matrix powers after stationary minorization -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace LambertDigits.Rates.Parry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite geometric expansion at block times. -/
theorem block_power_decomposition {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hπ : ∑ i, π i = 1)
    (hstat : π ᵥ* P = π) {m : ℕ} {ε : ℝ} (hε : ε < 1)
    (hminor : ∀ i j, ε * π j ≤ (P ^ m) i j) (k : ℕ) :
    (P ^ m) ^ k = (1 - (1 - ε) ^ k) • stationaryMatrix π +
      (1 - ε) ^ k • (residualMatrix P π m ε) ^ k := by
  let R := residualMatrix P π m ε
  have hR : R ∈ rowStochastic ℝ ι := residualMatrix_stochastic hP hπ hε hminor
  have hprojR : stationaryMatrix π * R = stationaryMatrix π :=
    stationaryMatrix_mul (residualMatrix_stationary hπ hstat hε)
  have hprojProj := stationaryMatrix_idempotent hπ
  change (P ^ m) ^ k = (1 - (1 - ε) ^ k) • stationaryMatrix π + (1 - ε) ^ k • R ^ k
  induction k with
  | zero => simp
  | succ k ih =>
    have hRkProj : R ^ k * stationaryMatrix π = stationaryMatrix π :=
      mul_stationaryMatrix ((rowStochastic ℝ ι).pow_mem hR k) π
    rw [pow_succ, ih, power_eq_stationary_residual π m hε]
    change ((1 - (1 - ε) ^ k) • stationaryMatrix π + (1 - ε) ^ k • R ^ k) *
      (ε • stationaryMatrix π + (1 - ε) • R) = _
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hprojR, hprojProj, hRkProj, ← pow_succ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]
    ring

/-- The exact decomposition at every integer time `km+t`; the remainder
factor is a genuine stochastic matrix. -/
theorem power_decomposition {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hπ : ∑ i, π i = 1)
    (hstat : π ᵥ* P = π) {m : ℕ} {ε : ℝ} (hε : ε < 1)
    (hminor : ∀ i j, ε * π j ≤ (P ^ m) i j) (k t : ℕ) :
    P ^ (k * m + t) = (1 - (1 - ε) ^ k) • stationaryMatrix π +
      (1 - ε) ^ k • ((residualMatrix P π m ε) ^ k * P ^ t) := by
  rw [pow_add, Nat.mul_comm k m, pow_mul,
    block_power_decomposition hP hπ hstat hε hminor k,
    add_mul, Matrix.smul_mul, Matrix.smul_mul,
    stationaryMatrix_mul (stationary_pow hstat t)]

/-- Entrywise relative error after `k` positive blocks. -/
theorem relative_entry_error_blocks {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hπpos : ∀ i, 0 < π i) (hπ : ∑ i, π i = 1)
    (hstat : π ᵥ* P = π) {m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (hminor : ∀ i j, ε * π j ≤ (P ^ m) i j) (k t : ℕ) (i j : ι) :
    |(P ^ (k * m + t)) i j / π j - 1| ≤ (1 - ε) ^ k / π j := by
  let R := residualMatrix P π m ε
  let A := R ^ k * P ^ t
  have hR : R ∈ rowStochastic ℝ ι := residualMatrix_stochastic hP hπ hε hminor
  have hA : A ∈ rowStochastic ℝ ι := (rowStochastic ℝ ι).mul_mem
    ((rowStochastic ℝ ι).pow_mem hR k) ((rowStochastic ℝ ι).pow_mem hP t)
  have hA0 : 0 ≤ A i j := nonneg_of_mem_rowStochastic hA
  have hA1 : A i j ≤ 1 := le_one_of_mem_rowStochastic hA
  have hπ1 : π j ≤ 1 := by
    rw [← hπ]
    exact single_le_sum (fun a _ => (hπpos a).le) (mem_univ j)
  have habs : |A i j - π j| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hπpos j]
  have heq : (P ^ (k * m + t)) i j / π j - 1 =
      ((1 - ε) ^ k / π j) * (A i j - π j) := by
    rw [power_decomposition hP hπ hstat hε hminor k t]
    change ((1 - (1 - ε) ^ k) * π j + (1 - ε) ^ k * A i j) / π j - 1 = _
    field_simp [(hπpos j).ne']
    <;> ring
  have hfrac : 0 ≤ (1 - ε) ^ k / π j :=
    div_nonneg (pow_nonneg (sub_nonneg.mpr hε.le) _) (hπpos j).le
  rw [heq, abs_mul, abs_of_nonneg hfrac]
  exact mul_le_of_le_one_right hfrac habs

end LambertDigits.Rates.Parry

#print axioms LambertDigits.Rates.Parry.power_decomposition
#print axioms LambertDigits.Rates.Parry.relative_entry_error_blocks
