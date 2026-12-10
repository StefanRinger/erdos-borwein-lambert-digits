import LambertDigits.Rates.Parry.StationaryMatrices
import Mathlib.Data.Finset.Lattice.Fold

/-! # The explicit stationary minorization -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace LambertDigits.Rates.Parry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Half the least entry ratio. -/
def minorizationConstant (P : Matrix ι ι ℝ) (π : ι → ℝ) (m : ℕ) : ℝ :=
  (univ.inf' univ_nonempty (fun ij : ι × ι => (P ^ m) ij.1 ij.2 / π ij.2)) / 2

/-- The smallest actual stationary state mass. -/
def stationaryMinimum (π : ι → ℝ) : ℝ := univ.inf' univ_nonempty π

/-- Strict positivity of a finite power gives a strictly positive literal minorization. -/
theorem minorizationConstant_pos {P : Matrix ι ι ℝ} {π : ι → ℝ} {m : ℕ}
    (hπ : ∀ j, 0 < π j) (hpos : ∀ i j, 0 < (P ^ m) i j) :
    0 < minorizationConstant P π m := by
  apply div_pos _ (by norm_num)
  apply (Finset.lt_inf'_iff _).mpr
  intro ij hij
  exact div_pos (hpos ij.1 ij.2) (hπ ij.2)

/-- Twice the chosen constant is a lower bound for every entry ratio. -/
theorem twice_minorizationConstant_le {P : Matrix ι ι ℝ} {π : ι → ℝ} {m : ℕ}
    (i j : ι) : 2 * minorizationConstant P π m ≤ (P ^ m) i j / π j := by
  have h := Finset.inf'_le (fun ij : ι × ι => (P ^ m) ij.1 ij.2 / π ij.2)
    (mem_univ (i,j))
  unfold minorizationConstant
  linarith

/-- Normalization of one stochastic row proves the required upper bound `ε≤1/2`. -/
theorem minorizationConstant_le_half {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hπpos : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1)
    (m : ℕ) : minorizationConstant P π m ≤ 1 / 2 := by
  let i : ι := Classical.choice inferInstance
  have hsum := Finset.sum_le_sum (s := (univ : Finset ι)) (fun j _ =>
    (le_div_iff₀ (hπpos j)).mp (twice_minorizationConstant_le (P := P) (m := m) i j))
  rw [← mul_sum, hπsum, mul_one,
    sum_row_of_mem_rowStochastic ((rowStochastic ℝ ι).pow_mem hP m)] at hsum
  linarith

/-- The literal constant minorizes every entry by its stationary mass. -/
theorem minorizationConstant_minorizes {P : Matrix ι ι ℝ} {π : ι → ℝ} {m : ℕ}
    (hπ : ∀ j, 0 < π j) (hpos : ∀ i j, 0 < (P ^ m) i j) (i j : ι) :
    minorizationConstant P π m * π j ≤ (P ^ m) i j := by
  have h := (le_div_iff₀ (hπ j)).mp (twice_minorizationConstant_le (P := P) (m := m) i j)
  have he := minorizationConstant_pos hπ hpos
  nlinarith [mul_pos he (hπ j)]

/-- The minimum stationary mass is positive. -/
theorem stationaryMinimum_pos {π : ι → ℝ} (hπ : ∀ j, 0 < π j) :
    0 < stationaryMinimum π := by
  apply (Finset.lt_inf'_iff _).mpr
  exact fun j _ => hπ j

/-- The minimum is bounded by each actual stationary mass. -/
theorem stationaryMinimum_le (π : ι → ℝ) (j : ι) : stationaryMinimum π ≤ π j :=
  Finset.inf'_le π (mem_univ j)

/-- Normalization bounds the stationary minimum by one. -/
theorem stationaryMinimum_le_one {π : ι → ℝ} (hπ : ∀ j, 0 ≤ π j)
    (hsum : ∑ j, π j = 1) : stationaryMinimum π ≤ 1 := by
  let j : ι := Classical.choice inferInstance
  exact (stationaryMinimum_le π j).trans (by
    rw [← hsum]
    exact single_le_sum (fun k _ => hπ k) (mem_univ j))

/-- The explicit constants give the actual stochastic residual kernel. -/
theorem minorization_residual_stochastic {P : Matrix ι ι ℝ} {π : ι → ℝ} {m : ℕ}
    (hP : P ∈ rowStochastic ℝ ι) (hπpos : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1)
    (hpos : ∀ i j, 0 < (P ^ m) i j) :
    residualMatrix P π m (minorizationConstant P π m) ∈ rowStochastic ℝ ι :=
  residualMatrix_stochastic hP hπsum (by linarith [minorizationConstant_le_half hP hπpos hπsum m])
    (minorizationConstant_minorizes hπpos hpos)

end LambertDigits.Rates.Parry

#print axioms LambertDigits.Rates.Parry.minorizationConstant_le_half
#print axioms LambertDigits.Rates.Parry.minorization_residual_stochastic
