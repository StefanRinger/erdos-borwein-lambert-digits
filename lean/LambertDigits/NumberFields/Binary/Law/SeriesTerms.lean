import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.Series

/-! # Actual terms at the shifted integer heights -/

noncomputable section
open LambertDigits.NumberFields.Galois
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem coeff_term_height (r n : ℕ) :
    (d.factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n =
      (d.unitMark n : ℝ) *
        (c : ℝ) ^ ((d.exponent n : ℤ) - ((r * n : ℕ) : ℤ)) := by
  have hc : (c : ℝ) ≠ 0 := by
    exact_mod_cast (by have := d.two_le_c; omega : c ≠ 0)
  rw [d.coeff_factor, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Nat.cast_pow, zpow_sub₀ hc, zpow_natCast, zpow_natCast, pow_mul]
  ring

theorem coeff_prefix_height (r N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N,
      (d.factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n) =
      ∑ n ∈ Finset.Icc 1 N,
        (d.unitMark n : ℝ) *
          (c : ℝ) ^ ((d.exponent n : ℤ) - ((r * n : ℕ) : ℤ)) := by
  apply Finset.sum_congr rfl
  intro n hn
  exact d.coeff_term_height r n

theorem seriesValue_height (r : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff =
      ∑' n : ℕ+, (d.unitMark n : ℝ) *
        (c : ℝ) ^ ((d.exponent n : ℤ) - ((r * (n : ℕ) : ℕ) : ℤ)) := by
  apply tsum_congr
  intro n
  exact d.coeff_term_height r n

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
