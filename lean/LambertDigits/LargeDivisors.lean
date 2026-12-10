import LambertDigits.LargeDivisorAnalytic
import LambertDigits.Divisors.SecondIsolation
import LambertDigits.Divisors.InitialMoment
import LambertDigits.Divisors.ValueLinearity

/-! # The complete large-divisor moment theorem

The arithmetic converse and the analytic transfer have the same literal
coefficient sequence and the same whole-tail moment. Integer Pisot bases
are included in the hypotheses without a separate construction.
-/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Divisors
open scoped BigOperators

namespace LambertDigits

/-- `thm:pisot-large-divisors`: the periodically twisted series
belongs to the base field exactly for finite coefficient support, and
is not normal in the Pisot base.
-/
theorem pisot_large_divisors_twisted {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ))
    (hχunit : ∀ z : ZMod d, IsUnit z → χ (z.val : ℤ) ≠ 0)
    (hcunit : ∀ a : ℕ, 0 < a → c a ≠ 0 → Nat.Coprime a d) :
    (betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n) ∈
        IntermediateField.adjoin ℚ ({β} : Set ℝ) ↔
      (Function.support c).Finite) ∧
      ¬ IsBetaNormal β
        (betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) := by
  refine ⟨⟨?_, ?_⟩, (large_divisor_twisted_analytic hβ hα hα1 hc χ d hd hχ).2.2.1⟩
  · exact finite_support_of_twisted_field hβ hα hα1 hc χ d hd hχ hχunit hcunit
  · exact fun hf => twisted_betaSeries_mem_of_finite_support hβ.1 hf χ d hd hχ

/-- `thm:pisot-large-divisors`: the ordinary Lambert value
belongs to the base field exactly for finite coefficient support, and
is not normal in the Pisot base.
-/
theorem pisot_large_divisors {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α) :
    (lambertValue β c ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ) ↔
      (Function.support c).Finite) ∧
      ¬ IsBetaNormal β (lambertValue β c) := by
  obtain ⟨C, hC, e, hbound⟩ := coefficient_polynomial_bound hα hc
  have heq := betaSeries_fullDivisorSum_eq_lambertValue hβ.1 hbound
  simpa only [one_mul, heq] using
    pisot_large_divisors_twisted hβ hα hα1 hc (fun _ => 1) 1
      (by norm_num) (fun _ => rfl) (by intros; norm_num)
      (by intros; exact Nat.coprime_one_right _)

/-- `thm:pisot-large-divisors`: the ordinary theorem under
the printed real-prefix supremum moment condition.
-/
theorem pisot_large_divisors_uniform {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasUniformTailMoment c α) :
    (lambertValue β c ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ) ↔
      (Function.support c).Finite) ∧
      ¬ IsBetaNormal β (lambertValue β c) :=
  pisot_large_divisors hβ hα hα1 ((hasUniformTailMoment_iff c α).mp hc)

/-- `thm:pisot-large-divisors`: the twisted theorem under
the printed real-prefix supremum moment condition.
-/
theorem pisot_large_divisors_twisted_uniform {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasUniformTailMoment c α)
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ))
    (hχunit : ∀ z : ZMod d, IsUnit z → χ (z.val : ℤ) ≠ 0)
    (hcunit : ∀ a : ℕ, 0 < a → c a ≠ 0 → Nat.Coprime a d) :
    (betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n) ∈
        IntermediateField.adjoin ℚ ({β} : Set ℝ) ↔
      (Function.support c).Finite) ∧
      ¬ IsBetaNormal β
        (betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) :=
  pisot_large_divisors_twisted hβ hα hα1
    ((hasUniformTailMoment_iff c α).mp hc) χ d hd hχ hχunit hcunit

/-- `thm:pisot-large-divisors` and `cor:thin`: the complete
field and nonnormality conclusions in the exponent-one thin case.
-/
theorem pisot_thin_lambert {β : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hc : LambertDigits.Applications.Classical.IsThin c) :
    (lambertValue β c ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ) ↔
      (Function.support c).Finite) ∧
      ¬ IsBetaNormal β (lambertValue β c) :=
  pisot_large_divisors hβ (by norm_num) le_rfl (hasLargeDivisorMoment_of_isThin hc)

/-- paragraph after `cor:pisot-prime-shifts`: thin additive
perturbations have the finite-support criterion for the combined
coefficient sequence, under the same fractional moment.
-/
theorem pisot_large_divisor_thin_perturbation {β α : ℝ} (hβ : IsPisot β)
    {c d : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α) (hd : LambertDigits.Applications.Classical.IsThin d) :
    (lambertValue β c + lambertValue β d ∈
        IntermediateField.adjoin ℚ ({β} : Set ℝ) ↔
      (Function.support (fun a => c a + d a)).Finite) ∧
      ¬ IsBetaNormal β (lambertValue β c + lambertValue β d) := by
  have heq := lambertValue_add_of_moments hβ.1 hα (by norm_num : (0 : ℝ) < 1)
    hc (hasLargeDivisorMoment_of_isThin hd)
  simpa only [heq] using pisot_large_divisors hβ hα hα1 (hc.add_thin hd hα hα1)

end LambertDigits

#print axioms LambertDigits.pisot_large_divisors_twisted
#print axioms LambertDigits.pisot_large_divisors
#print axioms LambertDigits.pisot_large_divisors_uniform
#print axioms LambertDigits.pisot_large_divisors_twisted_uniform
#print axioms LambertDigits.pisot_thin_lambert
#print axioms LambertDigits.pisot_large_divisor_thin_perturbation
