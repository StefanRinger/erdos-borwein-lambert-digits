import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.DitherProbability

/-! # Choosing a finite dither grid independently of the sample size

For fixed code size, Fejér scale and dimension, an even box length and a multiple
of `2F` can be chosen to satisfy the entire rounding budget. None of the choices
uses the arithmetic sample size `N`.
-/

namespace LambertDigits.Averages

/-- A sufficiently large multiple of `2F` gives an even box length and the exact
mesh bound in the discrete repair of Proposition. All choices depend only on
`s₀`, `C` and `T`, and the frequency scale is `F=s₀*C`.
-/
theorem exists_even_dither_grid {s₀ C : ℕ} (hs₀ : 0 < s₀) (hC : 0 < C) (T : ℕ) :
    ∃ q M : ℕ, 0 < q ∧ Even q ∧ q * s₀ = M ∧
      2 * (s₀ * C) ∣ M ∧ 2 * (s₀ * C) ≤ M ∧
      16 * Real.pi * T * (s₀ * C) * ((2 * (s₀ * C) : ℕ) : ℝ) ^ T ≤ M := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (16 * Real.pi * T * (s₀ * C) * ((2 * (s₀ * C) : ℕ) : ℝ) ^ T)
  let q := 2 * C * (n + 1)
  let M := 2 * (s₀ * C) * (n + 1)
  have hF : 0 < 2 * (s₀ * C) := by positivity
  have hnM : n + 1 ≤ M := by
    exact Nat.le_mul_of_pos_left (n + 1) hF
  refine ⟨q, M, by positivity, ⟨C * (n + 1), by dsimp [q]; ring⟩,
    by dsimp [q, M]; ring, ⟨n + 1, rfl⟩, ?_, ?_⟩
  · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  · have hnMr : (n : ℝ) ≤ M := by exact_mod_cast ((Nat.le_succ n).trans hnM)
    exact hn.le.trans hnMr

end LambertDigits.Averages
