import LambertDigits.Binary.ProxyLeftColumns
import LambertDigits.Binary.ProxyRightTail

/-! # Symmetric proxy windows: the complete deterministic Fourier error

The left omitted columns are exact integer jumps. The right omitted
columns are the signed real tail controlled by LambertDigits.Binary.ProxyRightTail.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary

theorem integer_denominator_mono {B b J : ℕ} {w : ℝ}
    (hden : ∃ z : ℤ, (B : ℝ) ^ b * w = z) (hJ : b ≤ J) :
    ∃ z : ℤ, (B : ℝ) ^ J * w = z := by
  obtain ⟨z, hz⟩ := hden
  refine ⟨(B : ℤ) ^ (J - b) * z, ?_⟩
  calc
    _ = (B : ℝ) ^ (J - b) * ((B : ℝ) ^ b * w) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hJ]
    _ = _ := by rw [hz]; push_cast; rfl

/-- The actual symmetric integer-column window (-J,J]. -/
def proxyWindowPrefix (B : ℕ) (s : Finset ℕ) (height : ℕ → ℤ)
    (weight : ℕ → ℝ) (J m : ℕ) : ℝ :=
  ∑ n ∈ s.filter (fun n => -(J : ℤ) < height n - m ∧ height n - m ≤ J),
    (B : ℝ) ^ ((m : ℤ) - height n) * weight n

theorem proxyPrefix_middle_add_right (B : ℕ) (s : Finset ℕ)
    (height : ℕ → ℤ) (weight : ℕ → ℝ) (J m : ℕ) :
    (∑ n ∈ s.filter (fun n => (m : ℤ) - J < height n),
      (B : ℝ) ^ ((m : ℤ) - height n) * weight n) =
    proxyWindowPrefix B s height weight J m + rightProxyPrefix B s height weight J m := by
  unfold proxyWindowPrefix rightProxyPrefix
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  by_cases hleft : (m : ℤ) - J < height n
  · by_cases hright : (m : ℤ) + J < height n
    · have hnot : ¬ (-(J : ℤ) < height n - m ∧ height n - m ≤ J) := by omega
      simp only [if_pos hleft, if_pos hright, if_neg hnot, zero_add]
    · have hmid : -(J : ℤ) < height n - m ∧ height n - m ≤ J := by omega
      simp only [if_pos hleft, if_neg hright, if_pos hmid, add_zero]
  · have hright : ¬ (m : ℤ) + J < height n := by omega
    have hnot : ¬ (-(J : ℤ) < height n - m ∧ height n - m ≤ J) := by omega
    simp only [if_neg hleft, if_neg hright, if_neg hnot, add_zero]

/-- Exact left cancellation followed by the right-tail character bound. -/
theorem proxyWindow_fourier_error_le {B b : ℕ} (s : Finset ℕ)
    (height : ℕ → ℤ) (weight : ℕ → ℝ)
    (hden : ∀ n ∈ s, ∃ z : ℤ, (B : ℝ) ^ b * weight n = z)
    (m J : ℕ) (hJ : b ≤ J) (h : ℤ) :
    ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) *
        ∑ n ∈ s, (B : ℝ) ^ ((m : ℤ) - height n) * weight n) -
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix B s height weight J m)‖ ≤
      (2 * Real.pi * |(h : ℝ)|) * |rightProxyPrefix B s height weight J m| := by
  have hdenJ : ∀ n ∈ s, ∃ z : ℤ, (B : ℝ) ^ J * weight n = z :=
    fun n hn => integer_denominator_mono (hden n hn) hJ
  rw [phaseChar_prefix_delete_left s height weight hdenJ m h,
    proxyPrefix_middle_add_right, norm_phaseChar_difference]
  have heq : (h : ℝ) * (proxyWindowPrefix B s height weight J m +
      rightProxyPrefix B s height weight J m) -
      (h : ℝ) * proxyWindowPrefix B s height weight J m =
      (h : ℝ) * rightProxyPrefix B s height weight J m := by ring
  rw [heq]
  have hh := LambertDigits.Digits.Laws.norm_phaseChar_sub_le
    ((h : ℝ) * rightProxyPrefix B s height weight J m) 0
  simpa only [LambertDigits.Digits.Laws.phaseChar_zero, sub_zero, abs_mul, mul_assoc] using hh

/-- The full finite time-window estimate, ready for division by the scale. -/
theorem proxyWindow_fourier_window_le {B b : ℕ} (hB : 2 ≤ B)
    (M s : Finset ℕ) (height : ℕ → ℤ) (weight : ℕ → ℝ)
    (hden : ∀ n ∈ s, ∃ z : ℤ, (B : ℝ) ^ b * weight n = z)
    {A : ℝ} (hA : 0 ≤ A) (hweight : ∀ n ∈ s, |weight n| ≤ A)
    (J : ℕ) (hJ : b ≤ J) (h : ℤ) :
    (∑ m ∈ M,
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) *
          ∑ n ∈ s, (B : ℝ) ^ ((m : ℤ) - height n) * weight n) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix B s height weight J m)‖) ≤
      (2 * Real.pi * |(h : ℝ)|) * A * s.card * ((B : ℝ)⁻¹) ^ J := by
  calc
    _ ≤ ∑ m ∈ M, (2 * Real.pi * |(h : ℝ)|) *
        |rightProxyPrefix B s height weight J m| :=
      sum_le_sum (fun m hm => proxyWindow_fourier_error_le s height weight hden m J hJ h)
    _ = (2 * Real.pi * |(h : ℝ)|) *
        ∑ m ∈ M, |rightProxyPrefix B s height weight J m| := (mul_sum _ _ _).symm
    _ ≤ (2 * Real.pi * |(h : ℝ)|) * (A * s.card * ((B : ℝ)⁻¹) ^ J) :=
      mul_le_mul_of_nonneg_left (rightProxyPrefix_window_le hB M s height weight hA hweight J)
        (by positivity)
    _ = _ := by ring

#print axioms integer_denominator_mono
#print axioms proxyPrefix_middle_add_right
#print axioms proxyWindow_fourier_error_le
#print axioms proxyWindow_fourier_window_le

end LambertDigits.Binary
