import LambertDigits.Divisors.ConditionalFilterError
import LambertDigits.Divisors.PatternFilterRealization

/-! # The common cutoff filter in periodic and fixed-pattern notation -/

noncomputable section
open Finset LambertDigits.Pisot.Geometry
open scoped Classical BigOperators

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: the finite-cutoff convolution used
in conditional estimates is the literal completed trace filter at the
shifted observation time.
-/
theorem cutoffKernelFilter_trace_eq {β : ℝ} (hβ : IsPisot β)
    (c : ℕ → ℤ) (χ : ℤ → ℤ) {J : ℝ} (hJ : 0 ≤ J)
    (hχ : ∀ z, |(χ z : ℝ)| ≤ J) (R : ℕ) (m j : ℤ) :
    cutoffKernelFilter (fun h => traceKernel hβ (h+j)) c χ R m =
      periodicTraceFilter hβ (fun n => χ n * periodicDivisorCutoff c R n) (m-j) := by
  let B : ℝ := ∑ a ∈ Icc 1 R, |(c a : ℝ)|
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  have hu (n : ℤ) : |((χ n * periodicDivisorCutoff c R n : ℤ) : ℝ)| ≤ J*B := by
    rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (hχ n) (abs_periodicDivisorCutoff_real_le c R n)
      (abs_nonneg _) hJ
  exact (periodicTraceFilter_shift_eq_tsum hβ _ (mul_nonneg hJ hB) hu m j).symm

/-- `eq:pisot-trace-filter`: on a compatible residue pattern
the conditional cutoff filter is exactly the finite pattern filter.
-/
theorem cutoffKernelFilter_pattern_eq {β : ℝ} (hβ : IsPisot β)
    (c : ℕ → ℤ) (r : PositiveResidues) (hr : CompatiblePositiveResidues r)
    (χ : ℤ → ℤ) {d : ℕ} (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ))
    (R M : ℕ) [NeZero M] (hdM : d ∣ M)
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ R → a ∣ M) (j : ℤ) :
    cutoffKernelFilter (fun h => traceKernel hβ (h+j)) c χ R (r M).val =
      patternTruncatedTraceFilter hβ c r χ d R j := by
  obtain ⟨J, hJ, hbound⟩ := LambertDigits.Normality.Divergence.Converse.periodic_integer_bounded χ hd hχ
  rw [cutoffKernelFilter_trace_eq hβ c χ hJ.le hbound,
    patternTruncatedTraceFilter_eq_periodic hβ c r hr χ hd hχ R M hdM hperiod j]

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.cutoffKernelFilter_trace_eq
#print axioms LambertDigits.Divisors.cutoffKernelFilter_pattern_eq
