import LambertDigits.Divisors.ComparisonFilters
import LambertDigits.Divisors.UniformWindowIsolation
import LambertDigits.Divisors.SparseSupport

/-! # The first coefficient comparison

The common integral grid for the two literal filters implies logarithmic
slice vanishing. The field-membership bridge supplies this grid with one
denominator for all comparison patterns in  `thm:pisot-large-divisors`.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- The first comparison closes the precise slice-vanishing interface
from the integral grid of its two actual pattern filters. -/
theorem logarithmic_slices_of_comparison_integrality
    {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hα : 0 < α)
    {c : ℕ → ℤ} (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) {d : ℕ} [NeZero d]
    (hχunit : ∀ z : ZMod d, IsUnit z → χ (z.val : ℤ) ≠ 0)
    {J : ℝ} (hJ : 0 < J) (hχ : ∀ z, |(χ z : ℝ)| ≤ J)
    {q : ℕ} (hq : 0 < q)
    (hgrid : ∀ (m p v : ℕ), 0 < m → Nat.Coprime m d → p.Prime →
      1 ≤ v → m.factorization p = v → ∀ j : ℕ, 1 ≤ j →
      ∃ z : ℤ, (q : ℝ) *
        (patternTraceFilter hβ c (baseResidues m)
          (comparisonDivisor m (centerShift p v)) χ d j -
        patternTraceFilter hβ c (changedResidues m p v)
          (comparisonDivisor m (centerShift p v)) χ d j) = z) :
    HasLogarithmicSliceVanishing c d := by
  obtain ⟨B, hB, e, hbound⟩ := comparison_difference_polynomial_growth hα hc χ hJ hχ
  obtain ⟨L, hL, hisolate⟩ := uniform_window_isolation hβ hq hB e
  refine ⟨L, hL, ?_⟩
  intro m hm hmd p v hp hv hmv hlarge
  have hzero : comparisonCoefficientDifference c χ d m p v 0 = 0 := by
    apply hisolate m hm ((p ^ v : ℕ) : ℝ) hlarge
      (comparisonCoefficientDifference c χ d m p v)
      (hbound d m p v hm hp hv hmv)
    · intro h hh hwindow
      have hwindowN : 3 * h.natAbs < p ^ v := by exact_mod_cast hwindow
      unfold comparisonCoefficientDifference
      rw [comparison_coefficients_agree c χ hm hmd hp hv hmv h hh hwindowN, sub_self]
    · intro j hj
      obtain ⟨z, hz⟩ := hgrid m p v hm hmd hp hv hmv j hj
      refine ⟨z, ?_⟩
      rw [comparison_filter_difference hβ hα hc χ hJ hχ d j hm hp hv hmv]
      exact hz
  rw [comparisonCoefficientDifference,
    comparison_coefficients_center_sub c χ hm hmd hp hv hmv] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left
    (hχunit (baseResidues m d) (baseResidues_isUnit m d hmd))

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.logarithmic_slices_of_comparison_integrality
