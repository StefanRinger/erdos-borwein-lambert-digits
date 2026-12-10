import LambertDigits.Digits.Laws.CircleModelBasis

/-!
# Finite prefix and Markov remainder of the actual binary model

Every statement concerns the existing product measure `columnProduct`
and the existing random series. The decomposition is used only under
actual summability, or almost surely, as appropriate.
-/

open MeasureTheory Finset Filter
open scoped BigOperators Topology

namespace LambertDigits.Certificates.Constants

noncomputable section

/-- The first `J` columns of the existing binary random series. -/
def binaryPrefix (J : ℕ) (ω : LambertDigits.Digits.Laws.BinarySample) : ℝ :=
  ∑ j ∈ Finset.range J, LambertDigits.Digits.Laws.binaryTerm j ω

@[fun_prop] theorem measurable_binaryPrefix (J : ℕ) :
    Measurable (binaryPrefix J) := by
  unfold binaryPrefix
  fun_prop

theorem binaryPrefix_nonneg (J : ℕ) (ω : LambertDigits.Digits.Laws.BinarySample) :
    0 ≤ binaryPrefix J ω :=
  Finset.sum_nonneg (fun j _ => LambertDigits.Digits.Laws.binaryTerm_nonneg j ω)

/-- Nonnegativity also holds outside the summability event. -/
theorem binaryRandomTail_nonneg (J : ℕ) (ω : LambertDigits.Digits.Laws.BinarySample) :
    0 ≤ LambertDigits.Digits.Laws.binaryRandomTail J ω :=
  tsum_nonneg (fun j => LambertDigits.Digits.Laws.binaryTerm_nonneg (J + j) ω)

theorem binaryRandomSeries_eq_prefix_add_tail (J : ℕ)
    (ω : LambertDigits.Digits.Laws.BinarySample)
    (hs : Summable (fun j => LambertDigits.Digits.Laws.binaryTerm j ω)) :
    LambertDigits.Digits.Laws.binaryRandomSeries ω =
      binaryPrefix J ω + LambertDigits.Digits.Laws.binaryRandomTail J ω := by
  simpa only [LambertDigits.Digits.Laws.binaryRandomSeries, binaryPrefix,
    LambertDigits.Digits.Laws.binaryRandomTail, Nat.add_comm] using
      (hs.sum_add_tsum_nat_add J).symm

theorem binaryRandomSeries_eq_prefix_add_tail_ae
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (J : ℕ) :
    ∀ᵐ ω ∂LambertDigits.Digits.Laws.columnProduct ρ,
      LambertDigits.Digits.Laws.binaryRandomSeries ω =
        binaryPrefix J ω + LambertDigits.Digits.Laws.binaryRandomTail J ω := by
  filter_upwards [LambertDigits.Digits.Laws.summable_binaryTerm_ae ρ hρ] with ω hω
  exact binaryRandomSeries_eq_prefix_add_tail J ω hω

/-- Markov for the actual positive column tail.
Using two nonnegative exponents avoids truncated subtraction
of natural numbers. -/
theorem binaryRandomTail_probability_le
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (J r : ℕ) :
    (LambertDigits.Digits.Laws.columnProduct ρ).real
      {ω | 1 / (2 : ℝ) ^ r ≤ LambertDigits.Digits.Laws.binaryRandomTail J ω} ≤
        (∫ n : ℕ, (n : ℝ) ∂ρ) * (2 : ℝ) ^ r / (2 : ℝ) ^ J := by
  have hp : 0 < (1 : ℝ) / (2 : ℝ) ^ r := by positivity
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (binaryRandomTail_nonneg J))
    (LambertDigits.Digits.Laws.integrable_binaryRandomTail ρ hρ J) (1 / (2 : ℝ) ^ r)
  rw [LambertDigits.Digits.Laws.integral_binaryRandomTail ρ hρ J] at h
  calc
    (LambertDigits.Digits.Laws.columnProduct ρ).real
        {ω | 1 / (2 : ℝ) ^ r ≤ LambertDigits.Digits.Laws.binaryRandomTail J ω} ≤
        ((∫ n : ℕ, (n : ℝ) ∂ρ) / (2 : ℝ) ^ J) / (1 / (2 : ℝ) ^ r) :=
      (le_div_iff₀ hp).2 (by simpa only [mul_comm] using h)
    _ = (∫ n : ℕ, (n : ℝ) ∂ρ) * (2 : ℝ) ^ r / (2 : ℝ) ^ J := by
      simp only [div_eq_mul_inv, one_mul, inv_inv]
      ring

end
end LambertDigits.Certificates.Constants

#check @LambertDigits.Certificates.Constants.binaryRandomSeries_eq_prefix_add_tail_ae
#print axioms LambertDigits.Certificates.Constants.binaryRandomSeries_eq_prefix_add_tail_ae
#check @LambertDigits.Certificates.Constants.binaryRandomTail_probability_le
#print axioms LambertDigits.Certificates.Constants.binaryRandomTail_probability_le
