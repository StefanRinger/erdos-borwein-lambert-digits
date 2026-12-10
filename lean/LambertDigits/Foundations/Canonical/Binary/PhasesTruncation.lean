import LambertDigits.Binary.ArithmeticTruncation
import LambertDigits.Foundations.Canonical.Binary.SequenceCircle

/-!
# The arithmetic truncation estimate on each original phase

Restricting a nonnegative time sum to one progression costs exactly the
fixed normalization factor q. No averaging across different phases occurs.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary

/-- A phase restriction costs only the fixed factor q. -/
theorem phaseFourierScaleMean_difference_le (B q ψ : ℕ) (x y : ℝ) (h : ℤ)
    {Y : ℝ} (hY : 0 < Y) :
    ‖phaseFourierScaleMean B q ψ x h Y - phaseFourierScaleMean B q ψ y h Y‖ ≤
      (q : ℝ) * ((∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m * x) -
          LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (B : ℝ) ^ m * y)‖) / Y) := by
  unfold phaseFourierScaleMean
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_div,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  calc
    _ ≤ ((q : ℝ) / Y) *
        ∑ m ∈ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m => m % q = ψ),
          ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((B : ℝ) ^ m * x)) -
            LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((B : ℝ) ^ m * y))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((q : ℝ) / Y) *
        ∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((B : ℝ) ^ m * x)) -
            LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((B : ℝ) ^ m * y))‖ := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m hm hnot => norm_nonneg _))
        (by positivity)
    _ = _ := by simp only [mul_assoc, div_mul_eq_mul_div, mul_div_assoc]

/-- Literal phase Fourier coefficients satisfy the same uniform truncation estimate. -/
theorem exists_phase_arithmetic_truncation_bound {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (h : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P k : ℕ, (∀ p ∈ d.S₀, p ≤ P) →
      ∀ ψ : ℕ, ∀ Y : ℝ, 1 ≤ Y →
        ‖phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
            (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) h Y -
          phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
            (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut P.primesLE k).coeff) h Y‖ ≤
        K * Real.sqrt (dStarMomentConstant d.S₀ * badTypeError P k) +
          (phasePeriod r t : ℝ) * arithmeticTailBound (r := r) d h Y := by
  obtain ⟨K, hK, hbound⟩ := exists_arithmetic_truncation_bound d hc hr h
  refine ⟨(phasePeriod r t : ℝ) * K, by positivity, ?_⟩
  intro P k hS ψ Y hY
  have hp := phaseFourierScaleMean_difference_le (c ^ r) (phasePeriod r t) ψ
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut P.primesLE k).coeff) h (by linarith : 0 < Y)
  apply hp.trans
  have hb := mul_le_mul_of_nonneg_left (hbound P k hS Y hY)
    (Nat.cast_nonneg (phasePeriod r t) : (0 : ℝ) ≤ phasePeriod r t)
  simpa only [arithmeticFourierError, mul_add, mul_assoc] using hb

#print axioms phaseFourierScaleMean_difference_le
#print axioms exists_phase_arithmetic_truncation_bound

end LambertDigits.Binary
