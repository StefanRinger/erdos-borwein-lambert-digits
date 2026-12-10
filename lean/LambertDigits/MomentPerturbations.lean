import LambertDigits.LargeDivisors
import LambertDigits.Divisors.AdditivePerturbations

/-! # Additive perturbations of the whole-tail moment theorem -/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Applications.Classical LambertDigits.Divisors LambertDigits.Averages
namespace LambertDigits

/-- paragraph after `cor:pisot-prime-shifts`: the literal
prime-power increment sequence is thin and gives the complete field
criterion for the actual additive series plus a moment Lambert series.
The vanishing formula outside prime powers is included explicitly.
-/
theorem pisot_moment_additive_perturbation {β α : ℝ} (hβ : IsPisot β)
    {f c : ℕ → ℤ} (hf : IsArithmeticAdditive f)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p^j) : ℝ)| ≤ C*(j : ℝ))
    (hsum : Summable (activePrimeReciprocals f))
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasUniformTailMoment c α) :
    let c' := additiveDivisorCoefficients f
    IsThin c' ∧
      (∀ p j : ℕ, p.Prime → 1 ≤ j → c' (p^j) = f (p^j)-f (p^(j-1))) ∧
      (∀ a : ℕ, (¬ ∃ p j : ℕ, p.Prime ∧ 1 ≤ j ∧ a=p^j) → c' a=0) ∧
      (betaSeries β f+lambertValue β c ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ) ↔
        (Function.support (fun a => c a+c' a)).Finite) ∧
      ¬ IsBetaNormal β (betaSeries β f+lambertValue β c) := by
  dsimp only
  have hd := LambertDigits.Thin.additiveDivisorCoefficients_isThin hgrowth hsum
  have hval : betaSeries β f+lambertValue β c =
      lambertValue β c+lambertValue β (additiveDivisorCoefficients f) := by
    rw [additive_betaSeries_eq_lambertValue hβ.1 hf hgrowth hsum, add_comm]
  have hh := pisot_large_divisor_thin_perturbation hβ hα hα1
    ((hasUniformTailMoment_iff c α).mp hc) hd
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · intro p j hp hj
    exact additiveDivisorCoefficients_prime_pow hf hp hj
  · intro a ha
    exact additiveDivisorCoefficients_eq_zero_of_not_prime_pow f ha
  · simpa only [hval] using hh.1
  · simpa only [hval] using hh.2

/-- paragraph after `cor:pisot-prime-shifts`: the same
criterion for the single original coefficient series f+1*c.
-/
theorem pisot_moment_additive_series {β α : ℝ} (hβ : IsPisot β)
    {f c : ℕ → ℤ} (hf : IsArithmeticAdditive f)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p^j) : ℝ)| ≤ C*(j : ℝ))
    (hsum : Summable (activePrimeReciprocals f))
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasUniformTailMoment c α) :
    (betaSeries β (fun n => f n+fullDivisorSum c n) ∈
        IntermediateField.adjoin ℚ ({β} : Set ℝ) ↔
      (Function.support (fun a => c a+additiveDivisorCoefficients f a)).Finite) ∧
      ¬ IsBetaNormal β (betaSeries β (fun n => f n+fullDivisorSum c n)) := by
  have hd := LambertDigits.Thin.additiveDivisorCoefficients_isThin hgrowth hsum
  have hm := (hasUniformTailMoment_iff c α).mp hc
  rw [additive_perturbation_eq_lambertValue hβ.1 hf hgrowth hsum hα hα1 hm]
  exact pisot_large_divisors hβ hα hα1 (hm.add_thin hd hα hα1)

end LambertDigits
#print axioms LambertDigits.pisot_moment_additive_perturbation
#print axioms LambertDigits.pisot_moment_additive_series
