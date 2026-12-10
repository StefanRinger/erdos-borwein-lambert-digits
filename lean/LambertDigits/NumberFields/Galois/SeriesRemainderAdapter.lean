import LambertDigits.Binary.ArithmeticTruncation

/-! A data-independent adapter from the finite source window to the series. -/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois
open LambertDigits.Binary

theorem series_phase_prefix_error_le {B : ℕ} (hB : 2 ≤ B) {C : ℝ} (hC : 0 ≤ C)
    (E : ℕ) (g : ℕ → ℤ)
    (hs : Summable (fun n : ℕ+ => (g (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)))
    (hg : ∀ n : ℕ, 0 < n → |(g n : ℝ)| ≤ C * (n : ℝ) ^ E)
    (h : ℤ) (m N : ℕ) (hm : 2 * m ≤ N) :
    ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m * LambertDigits.Resonance.ZeroBlocks.seriesValue B g) -
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m *
        ∑ n ∈ Ioc 0 N, (g n : ℝ) / (B : ℝ) ^ n)‖ ≤
      (2 * Real.pi * |(h : ℝ)|) * polynomialSqrtTail (B : ℝ) C E N := by
  have ht := scaled_coefficientTail_norm_le
    (show (1 : ℝ) < B by exact_mod_cast (by omega : 1 < B)) hC E
    (fun n => (g n : ℝ)) hg m N hm
  have he : (h : ℝ) * (B : ℝ) ^ m * LambertDigits.Resonance.ZeroBlocks.seriesValue B g -
      (h : ℝ) * (B : ℝ) ^ m * (∑ n ∈ Ioc 0 N, (g n : ℝ) / (B : ℝ) ^ n) =
      (h : ℝ) * ((B : ℝ) ^ m * coefficientTail (B : ℝ) (fun n => (g n : ℝ)) N) := by
    rw [seriesValue_eq_prefix_add_coefficientTail hs N]
    ring
  apply (LambertDigits.Digits.Laws.norm_phaseChar_sub_le _ _).trans
  rw [he, abs_mul]
  have hb := mul_le_mul_of_nonneg_left
    (show |(B : ℝ) ^ m * coefficientTail (B : ℝ) (fun n => (g n : ℝ)) N| ≤
      polynomialSqrtTail (B : ℝ) C E N by simpa only [Real.norm_eq_abs] using ht)
    (abs_nonneg (h : ℝ))
  have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Real.pi)
  simpa only [mul_assoc] using hh

theorem four_point_norm {x x' y y' : ℂ} :
    ‖x - y‖ ≤ ‖x - x'‖ + ‖x' - y'‖ + ‖y' - y‖ := by
  calc
    _ = ‖((x - x') + (x' - y')) + (y' - y)‖ := by congr 1; ring
    _ ≤ ‖(x - x') + (x' - y')‖ + ‖y' - y‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl

/-- Only a common polynomial majorant is needed beyond the finite prefix. -/
theorem finite_series_error_le_prefix {B : ℕ} (hB : 2 ≤ B) {C : ℝ} (hC : 0 ≤ C)
    (E : ℕ) (f g : ℕ → ℤ)
    (hsf : Summable (fun n : ℕ+ => (f (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)))
    (hsg : Summable (fun n : ℕ+ => (g (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)))
    (hf : ∀ n : ℕ, 0 < n → |(f n : ℝ)| ≤ C * (n : ℝ) ^ E)
    (hg : ∀ n : ℕ, 0 < n → |(g n : ℝ)| ≤ C * (n : ℝ) ^ E)
    (h : ℤ) (N : ℕ) (M : Finset ℕ) (hM : ∀ m ∈ M, 2 * m ≤ N) :
    (∑ m ∈ M,
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m * LambertDigits.Resonance.ZeroBlocks.seriesValue B f) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m * LambertDigits.Resonance.ZeroBlocks.seriesValue B g)‖) ≤
    (∑ m ∈ M,
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m *
        ∑ n ∈ Ioc 0 N, (f n : ℝ) / (B : ℝ) ^ n) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m *
          ∑ n ∈ Ioc 0 N, (g n : ℝ) / (B : ℝ) ^ n)‖) +
      (M.card : ℝ) * (2 * (2 * Real.pi * |(h : ℝ)|) * polynomialSqrtTail (B : ℝ) C E N) := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have h1 := series_phase_prefix_error_le hB hC E f hsf hf h m N (hM m hm)
  have h2 := series_phase_prefix_error_le hB hC E g hsg hg h m N (hM m hm)
  have hh := four_point_norm
    (x := LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m * LambertDigits.Resonance.ZeroBlocks.seriesValue B f))
    (x' := LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m *
      ∑ n ∈ Ioc 0 N, (f n : ℝ) / (B : ℝ) ^ n))
    (y := LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m * LambertDigits.Resonance.ZeroBlocks.seriesValue B g))
    (y' := LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m *
      ∑ n ∈ Ioc 0 N, (g n : ℝ) / (B : ℝ) ^ n))
  rw [norm_sub_rev] at h2
  linarith

#print axioms finite_series_error_le_prefix
end LambertDigits.NumberFields.Galois
