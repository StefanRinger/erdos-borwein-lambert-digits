import LambertDigits.Normality.Divergence.ZeroWeightedHeight
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.WeightedPrimeTails
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.WeightedRankin

/-! # Weighted actual heights for the divergence class -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv

open LambertDigits.Digits.Foundation.Resonant

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem residueHeight_prime_overflow_le {a c : ℕ} (d : MStarDataDiv a)
    (hc : 2 ≤ c) (w : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ w)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hPw : ∀ p ∈ P, w < p) (X r : ℕ) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => r ≤ (P.filter (fun p => p ∣ m)).card),
      (d.residueHeight c w m : ℝ)) ≤
      (X : ℝ) * d.residueHeightMeanBound c *
        (∑ p ∈ P, (1 : ℝ) / p) ^ r / (r.factorial : ℝ) := by
  have hmass : 1 + WeightedHeight.mass d c w (X + 3) ≤
      d.residueHeightMeanBound c := by
    have h := WeightedHeight.mass_le d hc w (X + 3)
    linarith
  have hbound := weighted_prime_overflow_le
    (WeightedHeight.indices d w (X + 3)) WeightedHeight.divisor
    (WeightedHeight.coefficient d c)
    (fun i _ => WeightedHeight.coefficient_nonneg d hc i)
    (fun i hi => WeightedHeight.divisor_pos d hi)
    P hP
    (fun p hp i hi => WeightedHeight.divisor_coprime d hS (hP p hp) (hPw p hp) hi)
    X r
  calc
    _ ≤ ∑ m ∈ (Ioc 0 X).filter (fun m => r ≤ (P.filter (fun p => p ∣ m)).card),
        (1 + WeightedHeight.weight d c w (X + 3) m) := by
      apply Finset.sum_le_sum
      intro m hm
      exact WeightedHeight.residueHeight_le_weight d hc w (mem_filter.mp hm).1
    _ ≤ (X : ℝ) * (1 + WeightedHeight.mass d c w (X + 3)) *
        (∑ p ∈ P, (1 : ℝ) / p) ^ r / (r.factorial : ℝ) := by
      simpa only [WeightedHeight.weight, WeightedHeight.mass] using hbound
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r.factorial)
      apply mul_le_mul_of_nonneg_right _
        (pow_nonneg (Finset.sum_nonneg (fun p _ => by positivity)) r)
      exact mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg X)

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem residueHeight_core_tail_fraction_le_exp {a c : ℕ} (d : MStarDataDiv a)
    (hc : 2 ≤ c) (w : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ w)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hPw : ∀ p ∈ P, w < p)
    {η D : ℝ} (hη : 0 ≤ η) (hD : 0 < D) {X : ℕ} (hX : 0 < X) :
    (∑ m ∈ (Ioc 0 X).filter
      (fun m => D < (primeProduct (P.filter (fun p => p ∣ m)) : ℝ)),
        (d.residueHeight c w m : ℝ)) / X ≤
      d.residueHeightMeanBound c *
        Real.exp ((∑ p ∈ P, ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)) - η * Real.log D) := by
  have hmass : 1 + WeightedHeight.mass d c w (X + 3) ≤
      d.residueHeightMeanBound c := by
    have h := WeightedHeight.mass_le d hc w (X + 3)
    linarith
  have hbound := weighted_core_tail_fraction_le_exp
    (WeightedHeight.indices d w (X + 3)) WeightedHeight.divisor
    (WeightedHeight.coefficient d c)
    (fun i _ => WeightedHeight.coefficient_nonneg d hc i)
    (fun i hi => WeightedHeight.divisor_pos d hi)
    P hP
    (fun p hp i hi => WeightedHeight.divisor_coprime d hS (hP p hp) (hPw p hp) hi)
    hη hD hX
  calc
    _ ≤ (∑ m ∈ (Ioc 0 X).filter
        (fun m => D < (primeProduct (P.filter (fun p => p ∣ m)) : ℝ)),
          (1 + WeightedHeight.weight d c w (X + 3) m)) / X := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
      apply Finset.sum_le_sum
      intro m hm
      exact WeightedHeight.residueHeight_le_weight d hc w (mem_filter.mp hm).1
    _ ≤ (1 + WeightedHeight.mass d c w (X + 3)) *
        Real.exp ((∑ p ∈ P, ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)) - η * Real.log D) := by
      simpa only [WeightedHeight.weight, WeightedHeight.mass] using hbound
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le

#check @residueHeight_prime_overflow_le
#print axioms residueHeight_prime_overflow_le
#check @residueHeight_core_tail_fraction_le_exp
#print axioms residueHeight_core_tail_fraction_le_exp

end MStarDataDiv
end LambertDigits.Normality.Divergence
