import LambertDigits.Digits.Laws.Heights
import LambertDigits.Digits.Laws.Tail

/-!
# The height-column tail is the complete source tail

This file is a pure absolutely convergent rearrangement.  It identifies the
column tail used in the Fourier approximation with the sum over every positive
source whose height is above `m+R`; repeated heights retain every mark.
-/

open Finset

namespace LambertDigits.Digits.Laws

noncomputable section

/-- The literal source tail, with the harmless zero-source term written explicitly. -/
def sourceTail (h u : ℕ → ℕ) (R m : ℕ) : ℝ :=
  ∑' n : ℕ, if m + R < h n then
    (u n : ℝ) * (2 : ℝ) ^ m / (2 : ℝ) ^ h n else 0

/-- A height cutoff is constant on each entire fibre. -/
theorem columnMass_height_cut (h u : ℕ → ℕ) (L a : ℕ) :
    columnMass h (fun n => if L < h n then u n else 0) a =
      if L < a then columnMass h u a else 0 := by
  classical
  by_cases ha : L < a
  · rw [if_pos ha]
    unfold columnMass
    apply sum_congr rfl
    intro n hn
    by_cases hna : h n = a <;> simp [hna, ha]
  · rw [if_neg ha]
    unfold columnMass
    apply sum_eq_zero
    intro n hn
    by_cases hna : h n = a <;> simp [hna, ha]

/-- The unscaled tail can first be regrouped into all its height fibres. -/
theorem source_height_tail_reindex (h u : ℕ → ℕ)
    (hh : ∀ n, n ≤ 2 * h n) (hu0 : u 0 = 0)
    (hs : Summable (fun n : ℕ => (u n : ℝ) / (2 : ℝ) ^ h n)) (L : ℕ) :
    (∑' j : ℕ, (columnMass h u (L + j + 1) : ℝ) / (2 : ℝ) ^ (L + j + 1)) =
      ∑' n : ℕ, if L < h n then (u n : ℝ) / (2 : ℝ) ^ h n else 0 := by
  let v : ℕ → ℕ := fun n => if L < h n then u n else 0
  have hv0 : v 0 = 0 := by simp [v, hu0]
  have hv : Summable (fun n : ℕ => (v n : ℝ) / (2 : ℝ) ^ h n) := by
    apply (hs.indicator {n | L < h n}).congr
    intro n
    by_cases hn : L < h n <;> simp [v, Set.indicator, hn]
  let g : ℕ → ℝ := fun a =>
    if L < a then (columnMass h u a : ℝ) / (2 : ℝ) ^ a else 0
  have hg : HasSum g (∑' n : ℕ, (v n : ℝ) / (2 : ℝ) ^ h n) := by
    apply (hasSum_columnMass h v hh hv0 hv).congr_fun
    intro a
    dsimp [v, g]
    rw [columnMass_height_cut]
    by_cases ha : L < a <;> simp [ha]
  have hhead : (∑ a ∈ range (L + 1), g a) = 0 := by
    apply sum_eq_zero
    intro a ha
    have hnot : ¬ L < a := by have := mem_range.mp ha; omega
    simp [g, hnot]
  have hshift := hg.summable.sum_add_tsum_nat_add (L + 1)
  rw [hhead, zero_add, hg.tsum_eq] at hshift
  calc
    _ = ∑' j : ℕ, g (j + (L + 1)) := by
      apply tsum_congr
      intro j
      have hj : L < j + (L + 1) := by omega
      have heq : L + j + 1 = j + (L + 1) := by omega
      simp [g, hj, heq]
    _ = ∑' n : ℕ, (v n : ℝ) / (2 : ℝ) ^ h n := hshift
    _ = _ := by
      apply tsum_congr
      intro n
      by_cases hn : L < h n <;> simp [v, hn]

/-- The scaled geometric column tail equals the literal complete source sum. -/
theorem columnTail_eq_sourceTail (h u : ℕ → ℕ)
    (hh : ∀ n, n ≤ 2 * h n) (hu0 : u 0 = 0)
    (hs : Summable (fun n : ℕ => (u n : ℝ) / (2 : ℝ) ^ h n)) (R m : ℕ) :
    columnTail (fun a => (columnMass h u a : ℝ)) R m = sourceTail h u R m := by
  unfold columnTail sourceTail
  calc
    _ = (2 : ℝ) ^ m *
        (∑' j : ℕ, (columnMass h u (m + R + j + 1) : ℝ) /
          (2 : ℝ) ^ (m + R + j + 1)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      have heq : m + R + j + 1 = m + (R + j + 1) := by omega
      rw [heq, pow_add (2 : ℝ) m (R + j + 1)]
      have hm : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      have hj : (2 : ℝ) ^ (R + j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
    _ = (2 : ℝ) ^ m *
        (∑' n : ℕ, if m + R < h n then (u n : ℝ) / (2 : ℝ) ^ h n else 0) := by
      rw [source_height_tail_reindex h u hh hu0 hs (m + R)]
    _ = _ := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      by_cases hn : m + R < h n
      · simp only [if_pos hn]
        ring
      · simp [hn]

/-- The displayed positive-source sum from the relevant section, with no discarded multiplicities.
-/
theorem sourceTail_eq_positive_sources (h u : ℕ → ℕ) (hu0 : u 0 = 0) (R m : ℕ) :
    sourceTail h u R m =
      ∑' n : {n : ℕ // 1 ≤ n ∧ m + R < h n},
        (u n.val : ℝ) * (2 : ℝ) ^ m / (2 : ℝ) ^ h n.val := by
  calc
    sourceTail h u R m =
        ∑' n : ℕ, ({n : ℕ | 1 ≤ n ∧ m + R < h n} : Set ℕ).indicator
          (fun n : ℕ => (u n : ℝ) * (2 : ℝ) ^ m / (2 : ℝ) ^ h n) n := by
      unfold sourceTail
      apply tsum_congr
      intro n
      by_cases hn0 : n = 0
      · simp [hn0, hu0, Set.indicator]
      · have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        by_cases hn : m + R < h n <;> simp [Set.indicator, hnpos, hn]
    _ = _ := (_root_.tsum_subtype {n : ℕ | 1 ≤ n ∧ m + R < h n}
      (fun n : ℕ => (u n : ℝ) * (2 : ℝ) ^ m / (2 : ℝ) ^ h n)).symm

/-- Final exact bridge from the analytic column remainder to the paper's sources. -/
theorem columnTail_eq_positive_sources (h u : ℕ → ℕ)
    (hh : ∀ n, n ≤ 2 * h n) (hu0 : u 0 = 0)
    (hs : Summable (fun n : ℕ => (u n : ℝ) / (2 : ℝ) ^ h n)) (R m : ℕ) :
    columnTail (fun a => (columnMass h u a : ℝ)) R m =
      ∑' n : {n : ℕ // 1 ≤ n ∧ m + R < h n},
        (u n.val : ℝ) * (2 : ℝ) ^ m / (2 : ℝ) ^ h n.val := by
  rw [columnTail_eq_sourceTail h u hh hu0 hs, sourceTail_eq_positive_sources h u hu0]

end
end LambertDigits.Digits.Laws
