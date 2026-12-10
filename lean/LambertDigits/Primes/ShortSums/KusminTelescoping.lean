import LambertDigits.Primes.ShortSums.FiniteAbel
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Finite telescoping kernel of the first derivative test

Multiplying the sequence by the inverses of its phase differences writes
its sum as a boundary term plus a variation term. For the later logarithmic
phase, the two bounds visible here must still be obtained from elementary
logarithm and sine inequalities.
-/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Discrete product rule, summed over an initial interval. -/
theorem sum_range_mul_sub_telescoping (b z : ℕ → ℂ) (N : ℕ) :
    ∑ i ∈ range N, b i * (z i - z (i + 1)) =
      b 0 * z 0 - b N * z N +
        ∑ i ∈ range N, (b (i + 1) - b i) * z (i + 1) := by
  have hterm (i : ℕ) : b i * (z i - z (i + 1)) =
      (b i * z i - b (i + 1) * z (i + 1)) +
        (b (i + 1) - b i) * z (i + 1) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_range_sub']

/-- A uniform gap of the phases from one and a bound on their
total variation control the unweighted sum. -/
theorem norm_sum_range_le_of_phase_gap_variation
    (z w : ℕ → ℂ) (N : ℕ) {d V : ℝ} (hd : 0 < d)
    (hz : ∀ i ≤ N, ‖z i‖ ≤ 1)
    (hstep : ∀ i < N, z (i + 1) = z i * w i)
    (hgap : ∀ i ≤ N, d ≤ ‖1 - w i‖)
    (hvariation : (∑ i ∈ range N, ‖w (i + 1) - w i‖) ≤ V) :
    ‖∑ i ∈ range N, z i‖ ≤ 2 / d + V / d ^ (2 : ℕ) := by
  let b : ℕ → ℂ := fun i => (1 - w i)⁻¹
  have hne (i : ℕ) (hi : i ≤ N) : 1 - w i ≠ 0 := by
    exact norm_pos_iff.mp (hd.trans_le (hgap i hi))
  have hb (i : ℕ) (hi : i ≤ N) : ‖b i‖ ≤ 1 / d := by
    change ‖(1 - w i)⁻¹‖ ≤ 1 / d
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hd (hgap i hi)
  have hbdiff (i : ℕ) (hi : i < N) :
      ‖b (i + 1) - b i‖ ≤ ‖w (i + 1) - w i‖ / d ^ (2 : ℕ) := by
    have hid : b (i + 1) - b i =
        (w (i + 1) - w i) / ((1 - w (i + 1)) * (1 - w i)) := by
      dsimp [b]
      field_simp [hne i (by omega), hne (i + 1) (by omega)]
      <;> ring
    rw [hid, norm_div, norm_mul]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hd)
    simpa only [pow_two] using
      mul_le_mul (hgap (i + 1) (by omega)) (hgap i (by omega)) hd.le
        (norm_nonneg _)
  have hsum : (∑ i ∈ range N, z i) =
      b 0 * z 0 - b N * z N +
        ∑ i ∈ range N, (b (i + 1) - b i) * z (i + 1) := by
    rw [← sum_range_mul_sub_telescoping]
    apply Finset.sum_congr rfl
    intro i hi
    have hiN := Finset.mem_range.mp hi
    rw [hstep i hiN]
    dsimp [b]
    field_simp [hne i (by omega)]
    <;> ring
  rw [hsum]
  calc
    ‖b 0 * z 0 - b N * z N +
        ∑ i ∈ range N, (b (i + 1) - b i) * z (i + 1)‖
      ≤ ‖b 0 * z 0‖ + ‖b N * z N‖ +
        ∑ i ∈ range N, ‖(b (i + 1) - b i) * z (i + 1)‖ := by
          exact (norm_add_le _ _).trans
            (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
    _ ≤ 1 / d + 1 / d +
        ∑ i ∈ range N, ‖w (i + 1) - w i‖ / d ^ (2 : ℕ) := by
      apply add_le_add
      · apply add_le_add
        · rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hz 0 (by omega))).trans
            (hb 0 (by omega))
        · rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hz N le_rfl)).trans
            (hb N le_rfl)
      · apply Finset.sum_le_sum
        intro i hi
        have hiN := Finset.mem_range.mp hi
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hz (i + 1) (by omega))).trans
          (hbdiff i hiN)
    _ ≤ 1 / d + 1 / d + V / d ^ (2 : ℕ) := by
      apply add_le_add le_rfl
      simpa only [div_eq_mul_inv, ← Finset.sum_mul] using
        mul_le_mul_of_nonneg_right hvariation (inv_nonneg.mpr (sq_nonneg d))
    _ = 2 / d + V / d ^ (2 : ℕ) := by ring

#print axioms sum_range_mul_sub_telescoping
#print axioms norm_sum_range_le_of_phase_gap_variation

end LambertDigits.Primes.ShortSums
