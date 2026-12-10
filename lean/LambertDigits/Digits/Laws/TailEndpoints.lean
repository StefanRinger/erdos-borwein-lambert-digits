import LambertDigits.Digits.Laws.Connection
import LambertDigits.Digits.Laws.SourcesTail
import LambertDigits.Digits.Laws.TailScales

/-!
# The source tail stated in the paper, with explicit constants

These statements are independent of the hit count laws. In the inner
sum, every positive source retains its actual integer mark.
No residue class reduction is made in the tail.
-/

open Finset

namespace LambertDigits.Digits.Laws

theorem qTwo_source_tail_eq (R m : ℕ) :
    sourceTail hMinus unitMark R m =
      columnTail (fun a => (columnsMinus a : ℝ)) R m := by
  exact (columnTail_eq_sourceTail hMinus unitMark source_bound_hMinus
    (by simp [unitMark]) summable_unit_height R m).symm

theorem erdosBorwein_source_tail_eq (R m : ℕ) :
    sourceTail hTau markU R m =
      columnTail (fun a => (columnsTau a : ℝ)) R m := by
  exact (columnTail_eq_sourceTail hTau markU source_bound_hTau
    (by simp [markU, LambertDigits.Digits.Foundation.BinaryObstruction.tau]) summable_mark_height R m).symm

/-- Unmarked tail, on every positive real scale: constant 6. -/
theorem qTwo_scale_tail_bound {R : ℕ} (hR : 1 ≤ R) {Y : ℝ} (hY : 0 < Y) :
    (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, sourceTail hMinus unitMark R m) / Y ≤
      6 / (2 : ℝ) ^ R * (1 + (R : ℝ) / Y) := by
  simp_rw [qTwo_source_tail_eq]
  have h := scale_columnTail_le_uniform (fun a => Nat.cast_nonneg (columnsMinus a))
    (by norm_num : (0 : ℝ) ≤ 2) columnsMinus_prefix hR hY
  norm_num only [show (3 : ℝ) * 2 = 6 by norm_num] at h
  exact h

/-- The full marked source tail required in the relevant section: constant 24.
-/
theorem erdosBorwein_scale_tail_bound {R : ℕ} (hR : 1 ≤ R) {Y : ℝ} (hY : 0 < Y) :
    (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, sourceTail hTau markU R m) / Y ≤
      24 / (2 : ℝ) ^ R * (1 + (R : ℝ) / Y) := by
  simp_rw [erdosBorwein_source_tail_eq]
  have h := scale_columnTail_le_uniform (fun a => Nat.cast_nonneg (columnsTau a))
    (by norm_num : (0 : ℝ) ≤ 8) columnsTau_prefix hR hY
  norm_num only [show (3 : ℝ) * 8 = 24 by norm_num] at h
  exact h

/-- The same theorem with the source condition written literally in the sum. -/
theorem erdosBorwein_scale_tail_bound_expanded {R : ℕ} (hR : 1 ≤ R)
    {Y : ℝ} (hY : 0 < Y) :
    (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      ∑' n : {n : ℕ // 1 ≤ n ∧ m + R < hTau n},
        (markU n.val : ℝ) * (2 : ℝ) ^ m / (2 : ℝ) ^ hTau n.val) / Y ≤
      24 / (2 : ℝ) ^ R * (1 + (R : ℝ) / Y) := by
  have hu0 : markU 0 = 0 := by simp [markU, LambertDigits.Digits.Foundation.BinaryObstruction.tau]
  simpa only [sourceTail_eq_positive_sources hTau markU hu0] using
    erdosBorwein_scale_tail_bound hR hY

end LambertDigits.Digits.Laws
