import LambertDigits.Binary.ProxyWindowError

/-! # The existing geometric window remainder with an L¹ sum of weights

The adapter applies the existing estimate to each individual source.
It requires no uniform bound on the individual unit marks.
-/
noncomputable section
open Finset LambertDigits.Binary
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois

theorem rightProxyPrefix_weighted_window_le {B : ℕ} (hB : 2 ≤ B)
    (M s : Finset ℕ) (height : ℕ → ℤ) (weight : ℕ → ℝ) (J : ℕ) :
    (∑ m ∈ M, |rightProxyPrefix B s height weight J m|) ≤
      (∑ n ∈ s, |weight n|) * ((B : ℝ)⁻¹) ^ J := by
  have hsingle (n : ℕ) :
      (∑ m ∈ M, |rightProxyPrefix B {n} height weight J m|) ≤
        |weight n| * ((B : ℝ)⁻¹) ^ J := by
    simpa only [card_singleton, Nat.cast_one, mul_one] using
      rightProxyPrefix_window_le hB M {n} height weight (abs_nonneg (weight n))
        (fun k hk => by simpa only [mem_singleton.mp hk] using le_rfl (a := |weight n|)) J
  have hsplit (m : ℕ) : rightProxyPrefix B s height weight J m =
      ∑ n ∈ s, rightProxyPrefix B {n} height weight J m := by
    simp only [rightProxyPrefix, sum_singleton]
  calc
    _ = ∑ m ∈ M, |∑ n ∈ s, rightProxyPrefix B {n} height weight J m| := by
      simp only [hsplit]
    _ ≤ ∑ m ∈ M, ∑ n ∈ s, |rightProxyPrefix B {n} height weight J m| :=
      sum_le_sum (fun m hm => abs_sum_le_sum_abs _ _)
    _ = ∑ n ∈ s, ∑ m ∈ M, |rightProxyPrefix B {n} height weight J m| := sum_comm
    _ ≤ ∑ n ∈ s, |weight n| * ((B : ℝ)⁻¹) ^ J :=
      sum_le_sum (fun n hn => hsingle n)
    _ = _ := (sum_mul _ _ _).symm

theorem proxyWindow_fourier_weighted_window_le {B b : ℕ} (hB : 2 ≤ B)
    (M s : Finset ℕ) (height : ℕ → ℤ) (weight : ℕ → ℝ)
    (hden : ∀ n ∈ s, ∃ z : ℤ, (B : ℝ) ^ b * weight n = z)
    (J : ℕ) (hJ : b ≤ J) (h : ℤ) :
    (∑ m ∈ M,
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) *
          ∑ n ∈ s, (B : ℝ) ^ ((m : ℤ) - height n) * weight n) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix B s height weight J m)‖) ≤
      (2 * Real.pi * |(h : ℝ)|) *
        (∑ n ∈ s, |weight n|) * ((B : ℝ)⁻¹) ^ J := by
  calc
    _ ≤ ∑ m ∈ M, (2 * Real.pi * |(h : ℝ)|) *
        |rightProxyPrefix B s height weight J m| :=
      sum_le_sum (fun m hm => proxyWindow_fourier_error_le s height weight hden m J hJ h)
    _ = (2 * Real.pi * |(h : ℝ)|) *
        ∑ m ∈ M, |rightProxyPrefix B s height weight J m| := (mul_sum _ _ _).symm
    _ ≤ (2 * Real.pi * |(h : ℝ)|) *
        ((∑ n ∈ s, |weight n|) * ((B : ℝ)⁻¹) ^ J) :=
      mul_le_mul_of_nonneg_left
        (rightProxyPrefix_weighted_window_le hB M s height weight J) (by positivity)
    _ = _ := by ring

#print axioms rightProxyPrefix_weighted_window_le
#print axioms proxyWindow_fourier_weighted_window_le
end LambertDigits.NumberFields.Galois
