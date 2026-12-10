import LambertDigits.Digits.Laws.Tail
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The positive tail at every real dyadic scale

The theorem applies at all positive scales, not only on a selected
scale set. The prefix moment of the height columns gives an explicit
constant. For mark moment 4, `D = 8`, so constant 24 suffices.
-/

open Finset

namespace LambertDigits.Digits.Laws

noncomputable section

theorem scale_columnTail_le {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {D : ℝ}
    (hD : 0 ≤ D)
    (hp : ∀ N : ℕ, (∑ n ∈ Icc 1 N, c n) ≤ D * N)
    (R : ℕ) {Y : ℝ} (hY : 0 < Y) :
    (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, columnTail c R m) / Y ≤
      D / (2 : ℝ) ^ R * (2 + ((R : ℝ) + 2) / Y) := by
  have hsub : (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, columnTail c R m) ≤
      ∑ m ∈ Icc 1 ⌊2 * Y⌋₊, columnTail c R m := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      have hm' := mem_Ioc.mp hm
      exact mem_Icc.mpr ⟨by omega, hm'.2⟩
    · intro m _ _
      exact columnTail_nonneg hc R m
  have hfloor : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  have hb := hsub.trans (sum_columnTail_le hc hp R ⌊2 * Y⌋₊)
  have hcoef : 0 ≤ D / (2 : ℝ) ^ R := by positivity
  calc
    _ ≤ (D / (2 : ℝ) ^ R * ((⌊2 * Y⌋₊ : ℝ) + R + 2)) / Y :=
      div_le_div_of_nonneg_right hb hY.le
    _ ≤ (D / (2 : ℝ) ^ R * (2 * Y + R + 2)) / Y := by
      apply div_le_div_of_nonneg_right _ hY.le
      exact mul_le_mul_of_nonneg_left (by linarith) hcoef
    _ = _ := by field_simp; ring

theorem scale_columnTail_le_uniform {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {D : ℝ}
    (hD : 0 ≤ D)
    (hp : ∀ N : ℕ, (∑ n ∈ Icc 1 N, c n) ≤ D * N)
    {R : ℕ} (hR : 1 ≤ R) {Y : ℝ} (hY : 0 < Y) :
    (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, columnTail c R m) / Y ≤
      (3 * D) / (2 : ℝ) ^ R * (1 + (R : ℝ) / Y) := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hbracket : 2 + ((R : ℝ) + 2) / Y ≤ 3 * (1 + (R : ℝ) / Y) := by
    have hratio := div_le_div_of_nonneg_right
      (show (R : ℝ) + 2 ≤ 3 * R by linarith) hY.le
    rw [mul_div_assoc] at hratio
    linarith
  calc
    _ ≤ D / (2 : ℝ) ^ R * (2 + ((R : ℝ) + 2) / Y) :=
      scale_columnTail_le hc hD hp R hY
    _ ≤ D / (2 : ℝ) ^ R * (3 * (1 + (R : ℝ) / Y)) :=
      mul_le_mul_of_nonneg_left hbracket (by positivity)
    _ = _ := by ring

end
end LambertDigits.Digits.Laws
