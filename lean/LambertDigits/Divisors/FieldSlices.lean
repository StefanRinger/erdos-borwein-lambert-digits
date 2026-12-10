import LambertDigits.Divisors.FirstComparison
import LambertDigits.Divisors.PatternIntegrality

/-! # Field membership forces logarithmic slice vanishing and sparse support

This closes the first comparison of  `thm:pisot-large-divisors`,
from the printed moment and field-membership hypotheses.
-/

noncomputable section
open LambertDigits.Pisot.Geometry
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: membership in the Pisot field forces
the top prime-power slice to vanish beyond a uniform logarithmic threshold.
-/
theorem logarithmic_slices_of_field
    {β α : ℝ} (hβ : IsPisot β) {c : ℕ → ℤ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ))
    (hχunit : ∀ z : ZMod d, IsUnit z → χ (z.val : ℤ) ≠ 0)
    (hx : betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n) ∈
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    HasLogarithmicSliceVanishing c d := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨q, hq, hint⟩ := fixed_pattern_integrality_of_field hβ hα hα1 hc χ d hd hχ hx
  obtain ⟨J, hJ, hχbound⟩ := LambertDigits.Normality.Divergence.Converse.periodic_integer_bounded χ hd hχ
  apply logarithmic_slices_of_comparison_integrality hβ hα hc χ hχunit hJ hχbound hq
  intro m p v hm hmd hp hv hmv j hj
  let D := comparisonDivisor m (centerShift p v)
  have hD (h : ℤ) : 0 < D h := comparisonDivisor_pos hm _ h
  have hpm : p ∣ m := by
    apply (hp.dvd_iff_one_le_factorization hm.ne').mpr
    omega
  have hbound (h : ℤ) : (D h : ℝ) ≤
      (8 * ((m : ℝ) + 2) ^ 6) * (1 + (h.natAbs : ℝ)) ^ 6 :=
    comparisonDivisor_real_bound hm hp hv hmv h
  obtain ⟨z, hz⟩ := hint (baseResidues m) (baseResidues_compatible m) D hD
    (fun h a ha => base_pattern_divisor_bound m (centerShift p v) h a ha)
    (8 * ((m : ℝ) + 2) ^ 6) (by positivity) 6 hbound j
  obtain ⟨z', hz'⟩ := hint (changedResidues m p v) (changedResidues_compatible m p v) D hD
    (fun h a ha => changed_pattern_divisor_bound m p v hp hpm h a ha)
    (8 * ((m : ℝ) + 2) ^ 6) (by positivity) 6 hbound j
  refine ⟨z - z', ?_⟩
  rw [mul_sub, hz, hz', Int.cast_sub]

/-- `thm:pisot-large-divisors`: the first comparison and the established
Möbius argument force the positive coefficient support into the sparse class.
-/
theorem sparse_support_of_field
    {β α : ℝ} (hβ : IsPisot β) {c : ℕ → ℤ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ))
    (hχunit : ∀ z : ZMod d, IsUnit z → χ (z.val : ℤ) ≠ 0)
    (hcunit : ∀ a : ℕ, 0 < a → c a ≠ 0 → Nat.Coprime a d)
    (hx : betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n) ∈
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    LambertDigits.Thin.HasSparseSupport (Function.support c) := by
  exact sparse_support_of_logarithmic_slices hcunit
    (logarithmic_slices_of_field hβ hα hα1 hc χ d hd hχ hχunit hx)

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.logarithmic_slices_of_field
#print axioms LambertDigits.Divisors.sparse_support_of_field
