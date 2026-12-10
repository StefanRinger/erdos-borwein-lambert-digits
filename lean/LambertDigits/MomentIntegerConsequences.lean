import LambertDigits.Divisors.MomentRecurrence
import LambertDigits.Divisors.UniformMoment

/-! # The integer-base consequences following the large-divisor theorem -/

noncomputable section
open Filter LambertDigits.Applications.Classical LambertDigits.Divisors
open scoped Classical Topology
namespace LambertDigits

/-- paragraph after `thm:pisot-large-divisors` and the proof of
`prop:badic`(i): the same strict approximation bound under the printed
whole-tail moment condition, for arbitrary signed integer coefficients.
-/
theorem moment_lambert_badic_approximation {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasUniformTailMoment c α)
    (hx : ∀ z : ℤ, lambertValue (B : ℝ) c ≠ (z : ℝ)) :
    BadicApproximationBound B (lambertValue (B : ℝ) c) := by
  have hm := (hasUniformTailMoment_iff c α).mp hc
  have he := lambertSeries_eq_lambertValue hB (coefficientPolynomialBound_of_moment hα hm)
  simpa only [he] using moment_badic_approximation hB hα hα1 hm (by simpa only [he] using hx)

/-- paragraph after `thm:pisot-large-divisors`: the reduced
rational denominator is coprime to the integer base under the same moment.
-/
theorem moment_lambert_denominator_coprime {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasUniformTailMoment c α) (r : ℚ)
    (hr : lambertValue (B : ℝ) c = (r : ℝ)) : r.den.Coprime B := by
  have hm := (hasUniformTailMoment_iff c α).mp hc
  have he := lambertSeries_eq_lambertValue hB (coefficientPolynomialBound_of_moment hα hm)
  exact moment_rational_denominator_coprime hB hα hα1 hm r (he.trans hr)

/-- paragraph after `thm:pisot-large-divisors`: the precise
supremum of the integer-base approximation exponents remains one.
-/
theorem moment_lambert_approximation_exponent {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasUniformTailMoment c α)
    (hx : ∀ z : ℤ, lambertValue (B : ℝ) c ≠ (z : ℝ)) :
    badicApproximationExponent B (lambertValue (B : ℝ) c) = 1 :=
  badicApproximationExponent_eq_one_of_bound hB
    (moment_lambert_badic_approximation hB hα hα1 hc hx)

/-- paragraph after `thm:pisot-large-divisors`: infinitely
many strict right returns. Nonnegative integer coefficients give a
slightly stronger statement than the printed indicator case.
-/
theorem moment_lambert_right_returns {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasUniformTailMoment c α)
    (hinf : (Function.support c).Infinite) (hpos : ∀ a, 0 ≤ c a) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ z : ℤ,
        (B : ℝ)^N * lambertValue (B : ℝ) c = lambertValue (B : ℝ) c+δ+z := by
  have hm := (hasUniformTailMoment_iff c α).mp hc
  have he := lambertSeries_eq_lambertValue hB (coefficientPolynomialBound_of_moment hα hm)
  simpa only [he] using moment_right_returns hB hα hα1 hm hinf hpos

/-- paragraph after `thm:pisot-large-divisors`: each initial
radix block recurs infinitely often with a strictly larger continuation.
All truncated prefix floors are retained, so every digit is retained.
-/
theorem moment_lambert_initial_blocks {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasUniformTailMoment c α)
    (hinf : (Function.support c).Infinite) (hpos : ∀ a, 0 ≤ c a) (k : ℕ) :
    ∃ᶠ N : ℕ in atTop, 1 ≤ N ∧
      Int.fract (lambertValue (B : ℝ) c) <
        Int.fract ((B : ℝ)^N*lambertValue (B : ℝ) c) ∧
      ∀ j : ℕ, j ≤ k →
        Int.floor ((B : ℝ)^j*Int.fract ((B : ℝ)^N*lambertValue (B : ℝ) c)) =
          Int.floor ((B : ℝ)^j*Int.fract (lambertValue (B : ℝ) c)) :=
  right_returns_initial_blocks hB (lambertValue (B : ℝ) c)
    (moment_lambert_right_returns hB hα hα1 hc hinf hpos) k

/-- paragraph after `thm:pisot-large-divisors`: the actual
base-B digits of each initial block recur at infinitely many later
positions, with the original strict larger-continuation assertion.
-/
theorem moment_lambert_digit_blocks {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasUniformTailMoment c α)
    (hinf : (Function.support c).Infinite) (hpos : ∀ a, 0 ≤ c a) (k : ℕ) :
    ∃ᶠ N : ℕ in atTop, 1 ≤ N ∧
      Int.fract (lambertValue (B : ℝ) c) <
        Int.fract ((B : ℝ)^N*lambertValue (B : ℝ) c) ∧
      ∀ j : ℕ, j < k →
        LambertDigits.Averages.digit B ((B : ℝ)^(N+j)*lambertValue (B : ℝ) c) =
          LambertDigits.Averages.digit B ((B : ℝ)^j*lambertValue (B : ℝ) c) := by
  apply (moment_lambert_initial_blocks hB hα hα1 hc hinf hpos k).mono
  intro N hN
  obtain ⟨hN,hgreater,hprefix⟩ := hN
  have hcode : LambertDigits.Averages.wordCode B k ((B : ℝ)^N*lambertValue (B : ℝ) c) =
      LambertDigits.Averages.wordCode B k (lambertValue (B : ℝ) c) := by
    simpa only [Int.floor_toNat, LambertDigits.Averages.wordCode] using
      congrArg Int.toNat (hprefix k le_rfl)
  have hd := LambertDigits.Averages.digit_eq_of_wordCode_eq (by omega : 0 < B) k _ _ hcode
  refine ⟨hN,hgreater,?_⟩
  intro j hj
  simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using hd j hj

end LambertDigits
#print axioms LambertDigits.moment_lambert_badic_approximation
#print axioms LambertDigits.moment_lambert_denominator_coprime
#print axioms LambertDigits.moment_lambert_approximation_exponent
#print axioms LambertDigits.moment_lambert_right_returns
#print axioms LambertDigits.moment_lambert_initial_blocks

#print axioms LambertDigits.moment_lambert_digit_blocks
