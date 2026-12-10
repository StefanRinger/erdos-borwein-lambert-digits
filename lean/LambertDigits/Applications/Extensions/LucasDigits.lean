

import LambertDigits.Applications.Extensions.LucasTruncation
import LambertDigits.Applications.Extensions.LucasZeroFrequency
import LambertDigits.Applications.Extensions.LucasNonnormal

/-! # Corollary, epsilon=+1, with literal full greedy digits

The generic algebraic and density argument has already been proved. These
adapters supply the original h-coefficients, the literal quadratic base,
and the actual reciprocal V-series. No MV14 assumption is needed.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry
open scoped Topology BigOperators

namespace LambertDigits.NumberFields.Galois

theorem lucasPlus_fullGreedyDigits_eq {k : ℤ} (hk : 3 ≤ k) (n : ℕ) :
    fullGreedyDigits (LambertDigits.Pisot.Transfer.quadraticBeta k 1) (LambertDigits.Pisot.Transfer.quadraticVSeries k 1) n =
      greedyDigit (LambertDigits.Pisot.Transfer.quadraticBeta k 1) (LambertDigits.Pisot.Transfer.quadraticVSeries k 1) n := by
  rw [fullGreedyDigits, normalizedValue_eq_self_of_Ico (lucasPlus_series_mem_Ico hk)]

theorem lucasPlus_nonzero_count_le_window {k : ℤ} (hk : 3 ≤ k) (N : ℕ) :
    ((range N).filter (fun n => fullGreedyDigits (LambertDigits.Pisot.Transfer.quadraticBeta k 1)
      (LambertDigits.Pisot.Transfer.quadraticVSeries k 1) n ≠ 0)).card ≤
      ((Icc 1 N).filter (fun m =>
        1 ≤ lucasWindow LambertDigits.NumberFields.Quadratic.h (LambertDigits.Pisot.Transfer.quadraticBeta k 1)⁻¹ m)).card :=
  PositiveQuadratic.nonzero_count_le_window LambertDigits.NumberFields.Quadratic.h_nonneg
    (lucasPlus_beta_gt_two hk) (lucasPlus_conjugate hk) (lucasPlus_hasSum hk)
    (lucasPlus_series_mem_Ico hk) N

/-- Part (2b): digit zero has natural frequency one in the full greedy expansion. -/
theorem cor_10_7_eps_plus_zero_frequency {k : ℤ} (hk : 3 ≤ k) :
    Tendsto (fullGreedyZeroNaturalFrequency (LambertDigits.Pisot.Transfer.quadraticBeta k 1)
      (LambertDigits.Pisot.Transfer.quadraticVSeries k 1)) atTop (𝓝 1) :=
  PositiveQuadratic.zero_natural_frequency LambertDigits.NumberFields.Quadratic.h_nonneg
    (lucasPlus_beta_gt_two hk) (lucasPlus_conjugate hk) (lucasPlus_hasSum hk)
    (lucasPlus_series_mem_Ico hk) (by norm_num : (0 : ℝ) ≤ 1)
    lucas_h_prefix lucas_h_sparse

/-- Both requested parts, for every integer k>=3 and epsilon=+1. -/
theorem cor_10_7_eps_plus {k : ℤ} (hk : 3 ≤ k) :
    (¬ IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta k 1) (LambertDigits.Pisot.Transfer.quadraticVSeries k 1)) ∧
      Tendsto (fullGreedyZeroNaturalFrequency (LambertDigits.Pisot.Transfer.quadraticBeta k 1)
        (LambertDigits.Pisot.Transfer.quadraticVSeries k 1)) atTop (𝓝 1) :=
  ⟨cor_10_7_eps_plus_not_normal hk, cor_10_7_eps_plus_zero_frequency hk⟩

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.cor_10_7_eps_plus_zero_frequency
#print axioms LambertDigits.NumberFields.Galois.cor_10_7_eps_plus
