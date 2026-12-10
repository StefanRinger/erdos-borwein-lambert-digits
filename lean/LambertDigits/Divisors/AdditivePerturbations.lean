import LambertDigits.Divisors.ValueLinearity
import LambertDigits.Thin.AdditiveCoefficients

/-! # The actual additive series in a moment Lambert perturbation

The prime-power increment sequence is thin and satisfies the positive-index
divisor identity. This module supplies its polynomial Lambert adapter.
-/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Applications.Classical LambertDigits.Averages
open scoped BigOperators
namespace LambertDigits.Divisors

/-- paragraph after `cor:pisot-prime-shifts`: the additive
power series equals the actual Lambert series of its thin increments
in every real base greater than one.
-/
theorem additive_betaSeries_eq_lambertValue {β : ℝ} (hβ : 1 < β)
    {f : ℕ → ℤ} (hf : IsArithmeticAdditive f)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p^j) : ℝ)| ≤ C*(j : ℝ))
    (hsum : Summable (activePrimeReciprocals f)) :
    betaSeries β f = lambertValue β (additiveDivisorCoefficients f) := by
  have hd := LambertDigits.Thin.additiveDivisorCoefficients_isThin hgrowth hsum
  obtain ⟨C,hC,e,hbound⟩ := coefficient_polynomial_bound
    (by norm_num : (0 : ℝ)<1) (hasLargeDivisorMoment_of_isThin hd)
  rw [← betaSeries_fullDivisorSum_eq_lambertValue hβ hbound]
  unfold betaSeries
  apply tsum_congr
  intro n
  rw [LambertDigits.Thin.fullDivisorSum_additiveDivisorCoefficients hf n.pos]

/-- paragraph after `cor:pisot-prime-shifts`: the original
combined coefficient series is the Lambert value of c+c', with all
positive coefficients and no rearrangement of a divergent series.
-/
theorem additive_perturbation_eq_lambertValue {β α : ℝ} (hβ : 1 < β)
    {f c : ℕ → ℤ} (hf : IsArithmeticAdditive f)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p^j) : ℝ)| ≤ C*(j : ℝ))
    (hsum : Summable (activePrimeReciprocals f))
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α) :
    betaSeries β (fun n => f n+fullDivisorSum c n) =
      lambertValue β (fun a => c a+additiveDivisorCoefficients f a) := by
  have hd := LambertDigits.Thin.additiveDivisorCoefficients_isThin hgrowth hsum
  have hm := hc.add_thin hd hα hα1
  obtain ⟨C,hC,e,hbound⟩ := coefficient_polynomial_bound hα hm
  rw [← betaSeries_fullDivisorSum_eq_lambertValue hβ hbound]
  unfold betaSeries
  apply tsum_congr
  intro n
  have he : fullDivisorSum (fun a=>c a+additiveDivisorCoefficients f a) n =
      fullDivisorSum c n+f n := by
    rw [fullDivisorSum, Finset.sum_add_distrib]
    change fullDivisorSum c n+fullDivisorSum (additiveDivisorCoefficients f) n = _
    rw [LambertDigits.Thin.fullDivisorSum_additiveDivisorCoefficients hf n.pos]
  rw [he, add_comm]

end LambertDigits.Divisors
#print axioms LambertDigits.Divisors.additive_betaSeries_eq_lambertValue
#print axioms LambertDigits.Divisors.additive_perturbation_eq_lambertValue
