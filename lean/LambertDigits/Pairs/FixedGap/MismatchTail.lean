import LambertDigits.Pairs.FixedGap.Assumptions
import LambertDigits.Pairs.FixedGap.ErrorBudget
import Mathlib.Analysis.PSeries

/-! # The exact mark-truncation tail and the vanishing relative rate -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:sg-mark-split (Equation C.16), summability of the
literal prime-square tail, without replacing it by a surrogate constant. -/
theorem primeSquareTailSummable (y : ℕ) :
    Summable (fun p : ℕ => if p.Prime ∧ y < p then (1 : ℝ) / (p : ℝ)^2 else 0) := by
  apply Summable.of_nonneg_of_le
    (fun p => by split_ifs <;> positivity)
    (fun p => by split_ifs <;> first | exact le_rfl | positivity)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

/-- Paper: eq:sg-mark-split (Equation C.16), the exact positive
error ε(y,k) is a finite quantity for every fixed pair of cuts. -/
theorem markCutoffErrorNonnegative (y k : ℕ) : 0 ≤ markCutoffError y k := by
  apply add_nonneg
  · exact sum_nonneg (fun p hp => by positivity)
  · exact tsum_nonneg (fun p => by split_ifs <;> positivity)

/-- Paper: eq:sg-mark-split (Equation C.16), the growing finite
square range is bounded by the fixed literal infinite prime tail. -/
theorem smallPrimeSquareTailLe (u : ℝ) (y : ℕ) :
    (∑ p ∈ (smallPrimes u).filter (fun p => y < p), (1 : ℝ) / (p : ℝ)^2) ≤
      ∑' p : ℕ, if p.Prime ∧ y < p then (1 : ℝ) / (p : ℝ)^2 else 0 := by
  calc
    _ = ∑ p ∈ (smallPrimes u).filter (fun p => y < p),
        (if p.Prime ∧ y < p then (1 : ℝ) / (p : ℝ)^2 else 0) := by
      apply sum_congr rfl
      intro p hp
      rw [if_pos ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩]
    _ ≤ _ := (primeSquareTailSummable y).sum_le_tsum _
      (fun p hp => by split_ifs <;> positivity)

/-- Paper: lem:sg-progressions (Lemma C.2), the literal relative
rate tends to zero through every real scale. -/
theorem relativeErrorRateTendsto :
    Tendsto relativeErrorRate atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hc := h.comp lambdaTendstoAtTop
  apply hc.congr'
  filter_upwards [lambdaTendstoAtTop.eventually_ge_atTop 0] with u hu
  simp only [Function.comp_apply, relativeErrorRate, Real.rpow_ofNat,
    Real.rpow_neg hu, div_eq_mul_inv]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.relativeErrorRateTendsto
