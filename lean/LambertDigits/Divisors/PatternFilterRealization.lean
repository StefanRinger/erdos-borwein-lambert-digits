import LambertDigits.Divisors.PatternFilterLimit
import LambertDigits.Divisors.PeriodicTraceFilter

/-! # Realization of finite pattern filters as actual periodic trace filters -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Pisot.Geometry LambertDigits.Normality.Divergence.Converse
open scoped Classical BigOperators

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: changing the observation time by j
shifts the genuine bilateral kernel by j, with the coefficient pattern fixed.
-/
theorem periodicTraceFilter_shift_eq_tsum {β : ℝ} (hβ : IsPisot β)
    (u : ℤ → ℤ) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n : ℤ, |(u n : ℝ)| ≤ C) (m j : ℤ) :
    periodicTraceFilter hβ u (m-j) =
      ∑' h : ℤ, traceKernel hβ (h+j) * (u (m+h) : ℝ) := by
  rw [periodicTraceFilter_eq_tsum hβ u hC hu]
  calc
    (∑' i : ℤ, traceKernel hβ i * (u (m-j+i) : ℝ)) =
        ∑' h : ℤ, traceKernel hβ (h+j) * (u (m-j+(h+j)) : ℝ) :=
      ((Equiv.addRight j).tsum_eq
        (fun i : ℤ => traceKernel hβ i * (u (m-j+i) : ℝ))).symm
    _ = _ := by
      apply tsum_congr
      intro h
      rw [show m-j+(h+j) = m+h by omega]

/-- `eq:pisot-trace-filter`: the finite pattern multiplier and
divisor cutoff are exactly the actual periodic input at its finite residue.
-/
theorem patternTruncatedCoefficient_eq_periodic
    (c : ℕ → ℤ) (r : PositiveResidues) (hr : CompatiblePositiveResidues r)
    (χ : ℤ → ℤ) {d : ℕ} (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ))
    (R M : ℕ) [NeZero M] (hdM : d ∣ M)
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ R → a ∣ M) (h : ℤ) :
    patternTruncatedCoefficient c r χ d R h =
      χ ((r M).val + h) * periodicDivisorCutoff c R ((r M).val + h) := by
  unfold patternTruncatedCoefficient
  rw [patternCutoff_eq_periodic c r hr R M hperiod h]
  congr 1
  apply periodic_eq_of_zmod_eq χ hχ
  letI : NeZero d := ⟨hd.ne'⟩
  have hred := hr d M hd (NeZero.pos M) hdM
  have hM : ((r M).val : ZMod d) = r d := by
    rw [ZMod.natCast_val]
    exact hred
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, hM]

/-- `eq:pisot-trace-filter`: every finite-cutoff compatible
pattern is realized by the original periodic filter at the exact residue
and observation shift, with no change of coefficients or kernel.
-/
theorem patternTruncatedTraceFilter_eq_periodic {β : ℝ} (hβ : IsPisot β)
    (c : ℕ → ℤ) (r : PositiveResidues) (hr : CompatiblePositiveResidues r)
    (χ : ℤ → ℤ) {d : ℕ} (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ))
    (R M : ℕ) [NeZero M] (hdM : d ∣ M)
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ R → a ∣ M) (j : ℤ) :
    patternTruncatedTraceFilter hβ c r χ d R j =
      periodicTraceFilter hβ (fun n => χ n * periodicDivisorCutoff c R n)
        ((r M).val-j) := by
  obtain ⟨J, hJ, hχbound⟩ := periodic_integer_bounded χ hd hχ
  let B : ℝ := ∑ a ∈ Icc 1 R, |(c a : ℝ)|
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  have hu (n : ℤ) : |((χ n * periodicDivisorCutoff c R n : ℤ) : ℝ)| ≤ J*B := by
    rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (hχbound n) (abs_periodicDivisorCutoff_real_le c R n)
      (abs_nonneg _) hJ.le
  rw [periodicTraceFilter_shift_eq_tsum hβ _ (mul_nonneg hJ.le hB) hu]
  apply tsum_congr
  intro h
  rw [patternTruncatedCoefficient_eq_periodic c r hr χ hd hχ R M hdM hperiod h]

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.periodicTraceFilter_shift_eq_tsum
#print axioms LambertDigits.Divisors.patternTruncatedCoefficient_eq_periodic
#print axioms LambertDigits.Divisors.patternTruncatedTraceFilter_eq_periodic
