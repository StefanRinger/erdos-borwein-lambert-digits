import LambertDigits.Divisors.ComparisonGrowth
import LambertDigits.Divisors.WindowTail

/-! # The literal difference of the two comparison filters

Absolute convergence justifies subtraction of the actual bilateral sums
in the proof of  `thm:pisot-large-divisors`.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- Every polynomially bounded sequence can be filtered by the exact trace kernel. -/
theorem traceKernel_mul_summable_of_polynomial
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (f : ℤ → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (e : ℕ)
    (hf : ∀ h : ℤ, |f h| ≤ A * (1 + (h.natAbs : ℝ)) ^ e) (j : ℕ) :
    Summable (fun h : ℤ => traceKernel hβ (h + (j : ℤ)) * f h) := by
  obtain ⟨C, hC, c, hc, hK⟩ := traceKernel_exponential_bound hβ
  apply (polynomial_window_tail_bound (traceKernel hβ) f hC.le hA hc hK e hf
    (W := 0) ?_ j).1
  intro h hh
  exact False.elim ((Nat.cast_nonneg h.natAbs : (0 : ℝ) ≤ h.natAbs).not_gt hh)

/-- Subtracting the two convergent literal filters gives precisely the
series of the complete integer coefficient differences. -/
theorem comparison_filter_difference
    {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hα : 0 < α)
    {c : ℕ → ℤ} (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) {J : ℝ} (hJ : 0 < J) (hχ : ∀ z, |(χ z : ℝ)| ≤ J)
    (d j : ℕ) {m p v : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hv : 1 ≤ v) (hmv : m.factorization p = v) :
    (∑' h : ℤ, traceKernel hβ (h + (j : ℤ)) *
        (comparisonCoefficientDifference c χ d m p v h : ℝ)) =
      patternTraceFilter hβ c (baseResidues m)
        (comparisonDivisor m (centerShift p v)) χ d j -
      patternTraceFilter hβ c (changedResidues m p v)
        (comparisonDivisor m (centerShift p v)) χ d j := by
  obtain ⟨C, hC, e, hpoly⟩ := moment_polynomial_bound hα hc
  have hpm : p ∣ m := by
    apply (hp.dvd_iff_one_le_factorization hm.ne').mpr
    omega
  have hb (h : ℤ) := comparison_pattern_coefficient_bound c χ hC.le hJ.le hχ e hpoly
    (baseResidues m) d hm hp hv hmv h (base_pattern_divisor_bound m (centerShift p v) h)
  have hd (h : ℤ) := comparison_pattern_coefficient_bound c χ hC.le hJ.le hχ e hpoly
    (changedResidues m p v) d hm hp hv hmv h
    (changed_pattern_divisor_bound m p v hp hpm h)
  have hsb := traceKernel_mul_summable_of_polynomial hβ
    (fun h => (patternCoefficient c (baseResidues m)
      (comparisonDivisor m (centerShift p v)) χ d h : ℝ))
    (by positivity : 0 ≤ (J * C * 8 ^ e) * ((m : ℝ) + 2) ^ (6 * e))
    (6 * e) hb j
  have hsd := traceKernel_mul_summable_of_polynomial hβ
    (fun h => (patternCoefficient c (changedResidues m p v)
      (comparisonDivisor m (centerShift p v)) χ d h : ℝ))
    (by positivity : 0 ≤ (J * C * 8 ^ e) * ((m : ℝ) + 2) ^ (6 * e))
    (6 * e) hd j
  simpa only [comparisonCoefficientDifference, Int.cast_sub, mul_sub,
    patternTraceFilter] using hsb.tsum_sub hsd

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.traceKernel_mul_summable_of_polynomial
#print axioms LambertDigits.Divisors.comparison_filter_difference
