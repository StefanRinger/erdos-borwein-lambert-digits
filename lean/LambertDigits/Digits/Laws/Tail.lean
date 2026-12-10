import LambertDigits.Averages.Basic.LogAverage
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Averaged positive height tails

This file needs no hit count law. A nonnegative column mass with a
linearly bounded prefix sum gives an explicitly small tail in
logarithmic mean. The tail function itself need not be pointwise
bounded; the proof uses discrete summation by parts.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

def columnTail (c : ℕ → ℝ) (R m : ℕ) : ℝ :=
  ∑' j : ℕ, c (m + R + j + 1) / (2 : ℝ) ^ (R + j + 1)

theorem columnTail_nonneg {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (R m : ℕ) :
    0 ≤ columnTail c R m :=
  tsum_nonneg (fun _ => div_nonneg (hc _) (by positivity))

theorem binary_linear_hasSum (A : ℝ) (R : ℕ) :
    HasSum (fun j : ℕ => (A + j) / (2 : ℝ) ^ (R + j + 1))
      ((A + 1) / (2 : ℝ) ^ R) := by
  have hg : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j) 2 := by
    convert! hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) using 1
    norm_num
  have hj : HasSum (fun j : ℕ => (j : ℝ) * (1 / 2 : ℝ) ^ j) 2 := by
    convert! hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) using 1
    norm_num
  have hs := ((hg.mul_left A).add hj).div_const ((2 : ℝ) ^ (R + 1))
  convert! hs using 1
  · funext j
    rw [show R + j + 1 = (R + 1) + j by omega, pow_add]
    simp only [one_div, inv_pow, ← div_eq_mul_inv]
    ring
  · rw [pow_succ]
    have hp : (2 : ℝ) ^ R ≠ 0 := by positivity
    field_simp

theorem column_le_of_prefix {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {D : ℝ}
    (hprefix : ∀ N : ℕ, ∑ n ∈ Icc 1 N, c n ≤ D * N) {n : ℕ} (hn : 1 ≤ n) :
    c n ≤ D * n := by
  calc
    c n ≤ ∑ a ∈ Icc 1 n, c a :=
      single_le_sum (fun a _ => hc a) (mem_Icc.mpr ⟨hn, le_rfl⟩)
    _ ≤ D * n := hprefix n

theorem shifted_prefix_le {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {D : ℝ}
    (hprefix : ∀ N : ℕ, ∑ n ∈ Icc 1 N, c n ≤ D * N) (N L : ℕ) :
    (∑ m ∈ Icc 1 N, c (m + L)) ≤ D * (N + L : ℕ) := by
  classical
  calc
    _ = ∑ a ∈ (Icc 1 N).image (fun m => m + L), c a := by
      rw [sum_image]
      intro a _ b _ hab
      exact Nat.add_right_cancel hab
    _ ≤ ∑ a ∈ Icc 1 (N + L), c a := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨m, hm, rfl⟩ := mem_image.mp ha
        have := mem_Icc.mp hm
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ _
        exact hc a
    _ ≤ _ := hprefix _

theorem summable_columnTail {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {D : ℝ}
    (hprefix : ∀ N : ℕ, ∑ n ∈ Icc 1 N, c n ≤ D * N) (R m : ℕ) :
    Summable (fun j : ℕ => c (m + R + j + 1) / (2 : ℝ) ^ (R + j + 1)) := by
  have hs := ((binary_linear_hasSum (m + R + 1 : ℝ) R).summable).mul_left D
  apply Summable.of_nonneg_of_le
    (fun _ => div_nonneg (hc _) (by positivity)) _ hs
  intro j
  have hp := column_le_of_prefix hc hprefix (n := m + R + j + 1) (by omega)
  calc
    _ ≤ D * ((m + R + j + 1 : ℕ) : ℝ) / 2 ^ (R + j + 1) :=
      div_le_div_of_nonneg_right hp (by positivity)
    _ = _ := by push_cast; ring

/-- Prefix estimate before logarithmic weighting. -/
theorem sum_columnTail_le {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {D : ℝ}
    (hprefix : ∀ N : ℕ, ∑ n ∈ Icc 1 N, c n ≤ D * N) (R N : ℕ) :
    (∑ m ∈ Icc 1 N, columnTail c R m) ≤
      D / (2 : ℝ) ^ R * (N + R + 2 : ℝ) := by
  have hs (m : ℕ) := summable_columnTail hc hprefix R m
  have hsmajor := ((binary_linear_hasSum (N + R + 1 : ℝ) R).summable).mul_left D
  calc
    _ = ∑' j : ℕ, ∑ m ∈ Icc 1 N,
        c (m + R + j + 1) / (2 : ℝ) ^ (R + j + 1) :=
      (Summable.tsum_finsetSum (fun m _ => hs m)).symm
    _ ≤ ∑' j : ℕ, D * ((N + R + 1 : ℝ) + j) / 2 ^ (R + j + 1) := by
      apply Summable.tsum_le_tsum
      · intro j
        rw [← sum_div]
        have hp := shifted_prefix_le hc hprefix N (R + j + 1)
        have heq : (∑ m ∈ Icc 1 N, c (m + R + j + 1)) =
            ∑ m ∈ Icc 1 N, c (m + (R + j + 1)) := by
          congr 1
          funext m
          congr 1
          omega
        rw [heq]
        convert div_le_div_of_nonneg_right hp
          (by positivity : (0 : ℝ) ≤ 2 ^ (R + j + 1)) using 1 <;>
          push_cast <;> ring
      · exact (hasSum_sum (fun m hm => (hs m).hasSum)).summable
      · simpa only [mul_div_assoc] using hsmajor
    _ = _ := by
      have hh := (binary_linear_hasSum (N + R + 1 : ℝ) R).mul_left D
      have heq := hh.tsum_eq
      simp_rw [mul_div_assoc]
      rw [heq]
      ring

/-- Partial summation is monotone in every prefix sum. -/
theorem reciprocal_sum_le_of_prefix_le {a b : ℕ → ℝ}
    (h : ∀ N : ℕ, 1 ≤ N → (∑ m ∈ Icc 1 N, a m) ≤ ∑ m ∈ Icc 1 N, b m)
    (N : ℕ) :
    (∑ m ∈ Icc 1 N, a m / m) ≤ ∑ m ∈ Icc 1 N, b m / m := by
  by_cases hN : 1 ≤ N
  · rw [LambertDigits.Averages.abel_identity a N hN,
      LambertDigits.Averages.abel_identity b N hN]
    apply add_le_add
    · exact div_le_div_of_nonneg_right (h N hN) (Nat.cast_nonneg N)
    · apply sum_le_sum
      intro k hk
      exact div_le_div_of_nonneg_right (h k (mem_Ico.mp hk).1) (by positivity)
  · have hz : N = 0 := by omega
    simp [hz]

/-- If every prefix is at most `A*N+B`, harmonic weighting costs `A*H_N+B`. -/
theorem reciprocal_sum_le_linear_prefix {a : ℕ → ℝ} {A B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ N : ℕ, ∑ m ∈ Icc 1 N, a m ≤ A * N + B) (N : ℕ) :
    (∑ m ∈ Icc 1 N, a m / m) ≤ A * LambertDigits.Averages.harm N + B := by
  classical
  let b : ℕ → ℝ := fun m => A + if m = 1 then B else 0
  have hb (M : ℕ) (hM : 1 ≤ M) :
      (∑ m ∈ Icc 1 M, b m) = A * M + B := by
    simp [b, sum_add_distrib, hM, mul_comm]
  have hm := reciprocal_sum_le_of_prefix_le (a := a) (b := b)
    (fun M hM => by rw [hb M hM]; exact h M) N
  by_cases hN : 1 ≤ N
  · convert hm using 1
    unfold b
    simp only [add_div, sum_add_distrib]
    rw [show (∑ m ∈ Icc 1 N, A / (m : ℝ)) = A * LambertDigits.Averages.harm N by
      simp [LambertDigits.Averages.harm, mul_sum, div_eq_mul_inv]]
    rw [show (∑ m ∈ Icc 1 N, (if m = 1 then B else 0) / (m : ℝ)) = B by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro m _ hm
        simp [hm]
      · intro hm
        exact False.elim (hm (mem_Icc.mpr ⟨le_rfl, hN⟩))]
  · have hz : N = 0 := by omega
    simpa [hz, LambertDigits.Averages.harm] using hB

/-- The required explicit logarithmically weighted tail estimate. -/
theorem log_sum_columnTail_le {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {D : ℝ}
    (hD : 0 ≤ D)
    (hprefix : ∀ N : ℕ, ∑ n ∈ Icc 1 N, c n ≤ D * N) (R N : ℕ) :
    (∑ m ∈ Icc 1 N, columnTail c R m / m) ≤
      D / (2 : ℝ) ^ R * (LambertDigits.Averages.harm N + R + 2) := by
  have h := reciprocal_sum_le_linear_prefix (a := columnTail c R)
    (A := D / 2 ^ R) (B := D / 2 ^ R * (R + 2 : ℝ)) (by positivity)
    (fun M => by
      have hh := sum_columnTail_le hc hprefix R M
      convert hh using 1 <;> ring) N
  convert h using 1 <;> ring

end
end LambertDigits.Digits.Laws
