import LambertDigits.Primes.ShortSums.LocalGrowth
import LambertDigits.Primes.ShortSums.LandauRates
import LambertDigits.PrimeInputs.LargeHeightEulerLog
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Norm bounds for L-functions at the Landau centers. -/
noncomputable section
open Complex
open scoped LSeries.notation
namespace LambertDigits.Primes.ShortSums

/-- The existing integral test also gives the direct modulus of L. -/
theorem norm_LFunction_le_principal {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [χ.LFunction_eq_LSeries hs]
  have hsum := χ.LSeriesSummable_of_one_lt_re hs
  have hmajor : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hterm : ∀ n : ℕ, ‖LSeries.term (↗χ) s n‖ ≤ (n : ℝ) ^ (-s.re) := by
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (by linarith : -s.re ≠ 0)]
    · rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
      exact div_le_div_of_nonneg_right (χ.norm_le_one _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    ((hsum.norm.tsum_le_tsum hterm hmajor).trans (LambertDigits.PrimeInputs.tsum_nat_rpow_neg_le hs))

/-- The 341 product theorem suffices for the lower modulus at the center. -/
theorem norm_LFunction_center_lower {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X γ : ℝ}
    (hX : 1 < X) (hL : 1000 ≤ Real.log X)
    (hupper : ‖(χ ^ 2).LFunction (⟨1 + 7 * width X, 2 * γ⟩ : ℂ)‖ ≤
      Real.exp (3 * Real.log (Real.log X))) :
    Real.exp (-3 * Real.log (Real.log X)) ≤
      ‖χ.LFunction (⟨1 + 7 * width X, γ⟩ : ℂ)‖ := by
  have hδ : 0 < width X := by unfold width; positivity
  have hx : 0 < 7 * width X := by positivity
  have hprod := χ.norm_LFunction_product_ge_one hx γ
  have h₀ : (1 + ((7 * width X : ℝ) : ℂ)) =
      ((1 + 7 * width X : ℝ) : ℂ) := by push_cast; ring
  have h₁ : (1 + ((7 * width X : ℝ) : ℂ) + I * (γ : ℂ)) =
      (⟨1 + 7 * width X, γ⟩ : ℂ) := by apply Complex.ext <;> simp
  have h₂ : (1 + ((7 * width X : ℝ) : ℂ) + 2 * I * (γ : ℂ)) =
      (⟨1 + 7 * width X, 2 * γ⟩ : ℂ) := by apply Complex.ext <;> simp
  rw [h₁, h₂, h₀, norm_mul, norm_mul, norm_pow, norm_pow] at hprod
  apply norm_lower_of_product_341 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (Real.log_nonneg (show 1 ≤ Real.log X by linarith)) hprod
      ?_ hupper
  have hn := norm_LFunction_le_principal (1 : DirichletCharacter ℂ q)
    (s := ((1 + 7 * width X : ℝ) : ℂ)) (by simp; positivity)
  exact hn.trans (by simpa using principal_majorant_le_exp hL)

#print axioms norm_LFunction_le_principal
#print axioms norm_LFunction_center_lower
end LambertDigits.Primes.ShortSums
