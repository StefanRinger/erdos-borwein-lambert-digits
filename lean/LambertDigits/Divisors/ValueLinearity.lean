import LambertDigits.Divisors.PolynomialLambert
import LambertDigits.Divisors.Moments
import LambertDigits.Divisors.MomentClosure
import LambertDigits.Divisors.ExponentBounds

/-! # Linearity of the actual convergent Lambert values

These identities use absolute convergence supplied by the moment
condition. They also cover the thin perturbations discussed after the
large-divisor theorem.
-/

noncomputable section
open scoped BigOperators

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: addition of polynomially
bounded integer coefficients is addition of the actual Lambert values.
-/
theorem lambertValue_add {β : ℝ} (hβ : 1 < β) {c d : ℕ → ℤ}
    {C D : ℝ} {e f : ℕ}
    (hc : ∀ n : ℕ, 0 < n → |(c n : ℝ)| ≤ C * (n : ℝ) ^ e)
    (hd : ∀ n : ℕ, 0 < n → |(d n : ℝ)| ≤ D * (n : ℝ) ^ f) :
    lambertValue β (fun a => c a + d a) =
      lambertValue β c + lambertValue β d := by
  unfold lambertValue
  simp_rw [Int.cast_add, add_div]
  exact (summable_lambertValue_terms hβ hc).tsum_add
    (summable_lambertValue_terms hβ hd)

/-- `thm:pisot-large-divisors`: linearity under positive
whole-tail moments, which may have different exponents.
-/
theorem lambertValue_add_of_moments {β α η : ℝ} (hβ : 1 < β)
    {c d : ℕ → ℤ} (hα : 0 < α) (hη : 0 < η)
    (hc : HasLargeDivisorMoment c α) (hd : HasLargeDivisorMoment d η) :
    lambertValue β (fun a => c a + d a) =
      lambertValue β c + lambertValue β d := by
  obtain ⟨C, hC, e, hcb⟩ := coefficient_polynomial_bound hα hc
  obtain ⟨D, hD, f, hdb⟩ := coefficient_polynomial_bound hη hd
  exact lambertValue_add hβ hcb hdb

/-- paragraph after `cor:pisot-prime-shifts`: adding thin
coefficients preserves the given fractional whole-tail moment.
-/
theorem HasLargeDivisorMoment.add_thin {c d : ℕ → ℤ} {α : ℝ}
    (hc : HasLargeDivisorMoment c α) (hd : LambertDigits.Applications.Classical.IsThin d)
    (hα : 0 < α) (hα1 : α ≤ 1) :
    HasLargeDivisorMoment (fun a => c a + d a) α :=
  hc.add ((hasLargeDivisorMoment_of_isThin hd).of_exponent_le hα hα1) hα.le hα1

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.lambertValue_add
#print axioms LambertDigits.Divisors.lambertValue_add_of_moments
#print axioms LambertDigits.Divisors.HasLargeDivisorMoment.add_thin
