import LambertDigits.Foundations.Analytic.LiteralZeroHeight
import LambertDigits.Foundations.Analytic.LiteralHeightWeightMass
import LambertDigits.Normality.Divergence.ZeroWeightedExceptions

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.Resonant
set_option backward.isDefEq.respectTransparency false

/-- Paper: zero:onepoint, the full literal weight 1+hat h in the prime-overflow inequality.
-/
theorem literalWeightedPrimeOverflow {a c : ℕ} (d : MStarDataDiv a)
    (hc : 2 ≤ c) (w : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ w)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hPw : ∀ p ∈ P, w < p) (X r : ℕ) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => r ≤ (P.filter (fun p => p ∣ m)).card),
      (1 + literalZeroHeight d c w m)) ≤
      (X : ℝ) * d.residueHeightMeanBound c *
        (∑ p ∈ P, (1 : ℝ) / p) ^ r / (r.factorial : ℝ) := by
  have hmass : 1 + LambertDigits.Foundations.Analytic.LiteralHeightWeight.mass d c w (X + 3) ≤
      d.residueHeightMeanBound c := by
    have h := LambertDigits.Foundations.Analytic.LiteralHeightWeight.mass_le d hc w (X + 3)
    linarith
  have hbound := weighted_prime_overflow_le
    (LambertDigits.Foundations.Analytic.LiteralHeightWeight.indices d w (X + 3)) LambertDigits.Foundations.Analytic.LiteralHeightWeight.divisor
    (LambertDigits.Foundations.Analytic.LiteralHeightWeight.coefficient d c)
    (fun i _ => LambertDigits.Foundations.Analytic.LiteralHeightWeight.coefficient_nonneg d hc i)
    (fun i hi => LambertDigits.Foundations.Analytic.LiteralHeightWeight.divisor_pos d hi)
    P hP
    (fun p hp i hi => LambertDigits.Foundations.Analytic.LiteralHeightWeight.divisor_coprime d hS (hP p hp) (hPw p hp) hi)
    X r
  calc
    _ ≤ ∑ m ∈ (Ioc 0 X).filter (fun m => r ≤ (P.filter (fun p => p ∣ m)).card),
        (1 + LambertDigits.Foundations.Analytic.LiteralHeightWeight.weight d c w (X + 3) m) := by
      apply Finset.sum_le_sum
      intro m hm
      exact add_le_add le_rfl (literalZeroHeightLeWeight d hc w (mem_filter.mp hm).1)
    _ ≤ (X : ℝ) * (1 + LambertDigits.Foundations.Analytic.LiteralHeightWeight.mass d c w (X + 3)) *
        (∑ p ∈ P, (1 : ℝ) / p) ^ r / (r.factorial : ℝ) := by
      simpa only [LambertDigits.Foundations.Analytic.LiteralHeightWeight.weight, LambertDigits.Foundations.Analytic.LiteralHeightWeight.mass] using hbound
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r.factorial)
      apply mul_le_mul_of_nonneg_right _
        (pow_nonneg (Finset.sum_nonneg (fun p _ => by positivity)) r)
      exact mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg X)

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem literalWeightedCoreTail {a c : ℕ} (d : MStarDataDiv a)
    (hc : 2 ≤ c) (w : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ w)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hPw : ∀ p ∈ P, w < p)
    {η D : ℝ} (hη : 0 ≤ η) (hD : 0 < D) {X : ℕ} (hX : 0 < X) :
    (∑ m ∈ (Ioc 0 X).filter
      (fun m => D < (primeProduct (P.filter (fun p => p ∣ m)) : ℝ)),
        (1 + literalZeroHeight d c w m)) / X ≤
      d.residueHeightMeanBound c *
        Real.exp ((∑ p ∈ P, ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)) - η * Real.log D) := by
  have hmass : 1 + LambertDigits.Foundations.Analytic.LiteralHeightWeight.mass d c w (X + 3) ≤
      d.residueHeightMeanBound c := by
    have h := LambertDigits.Foundations.Analytic.LiteralHeightWeight.mass_le d hc w (X + 3)
    linarith
  have hbound := weighted_core_tail_fraction_le_exp
    (LambertDigits.Foundations.Analytic.LiteralHeightWeight.indices d w (X + 3)) LambertDigits.Foundations.Analytic.LiteralHeightWeight.divisor
    (LambertDigits.Foundations.Analytic.LiteralHeightWeight.coefficient d c)
    (fun i _ => LambertDigits.Foundations.Analytic.LiteralHeightWeight.coefficient_nonneg d hc i)
    (fun i hi => LambertDigits.Foundations.Analytic.LiteralHeightWeight.divisor_pos d hi)
    P hP
    (fun p hp i hi => LambertDigits.Foundations.Analytic.LiteralHeightWeight.divisor_coprime d hS (hP p hp) (hPw p hp) hi)
    hη hD hX
  calc
    _ ≤ (∑ m ∈ (Ioc 0 X).filter
        (fun m => D < (primeProduct (P.filter (fun p => p ∣ m)) : ℝ)),
          (1 + LambertDigits.Foundations.Analytic.LiteralHeightWeight.weight d c w (X + 3) m)) / X := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
      apply Finset.sum_le_sum
      intro m hm
      exact add_le_add le_rfl (literalZeroHeightLeWeight d hc w (mem_filter.mp hm).1)
    _ ≤ (1 + LambertDigits.Foundations.Analytic.LiteralHeightWeight.mass d c w (X + 3)) *
        Real.exp ((∑ p ∈ P, ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)) - η * Real.log D) := by
      simpa only [LambertDigits.Foundations.Analytic.LiteralHeightWeight.weight, LambertDigits.Foundations.Analytic.LiteralHeightWeight.mass] using hbound
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalWeightedPrimeOverflow
#print axioms LambertDigits.Foundations.Analytic.literalWeightedCoreTail
