import LambertDigits.Pisot.Transfer.Basis
import LambertDigits.Resonance.Geometry.Converse.Diophantine
import Mathlib.Data.Nat.Prime.Basic

/-! # The exceptional bases in Corollary

This is the elementary classification of the integral bases multiplicatively
dependent with 2.  No logarithmic-forms or normality assumption is used here.
-/

noncomputable section

namespace LambertDigits.Pisot.Transfer

/-- The exceptional set `{2^j: j ≥ 1}` in Corollary.
-/
def IsPositivePowerOfTwo (β : ℝ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ β = (2 : ℝ) ^ j

theorem isPositivePowerOfTwo_natCast_iff (B : ℕ) :
    IsPositivePowerOfTwo (B : ℝ) ↔ ∃ j : ℕ, 1 ≤ j ∧ B = 2 ^ j := by
  constructor
  · rintro ⟨j, hj, hB⟩
    exact ⟨j, hj, by exact_mod_cast hB⟩
  · rintro ⟨j, hj, hB⟩
    exact ⟨j, hj, by exact_mod_cast hB⟩

theorem IsPositivePowerOfTwo.isIntegerBase {β : ℝ}
    (hβ : IsPositivePowerOfTwo β) : LambertDigits.Pisot.Geometry.IsIntegerBase β := by
  obtain ⟨j, _, rfl⟩ := hβ
  refine ⟨(2 : ℤ) ^ j, ?_⟩
  norm_cast

theorem not_isPositivePowerOfTwo_of_not_integer {β : ℝ}
    (hβ : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) : ¬ IsPositivePowerOfTwo β :=
  fun h => hβ h.isIntegerBase

theorem IsPositivePowerOfTwo.eq_two_or_larger_power {β : ℝ}
    (hβ : IsPositivePowerOfTwo β) :
    β = 2 ∨ ∃ j : ℕ, 2 ≤ j ∧ β = (2 : ℝ) ^ j := by
  obtain ⟨j, hj, hβ⟩ := hβ
  by_cases hj1 : j = 1
  · left
    simpa only [hj1, pow_one] using hβ
  · exact Or.inr ⟨j, by omega, hβ⟩

/-- For a natural base at least 2, dependence with 2 is precisely being a
positive integral power of 2.  The reverse implication uses the divisors of
a prime power, not unique-factorization data supplied as an assumption. -/
theorem multiplicativelyIndependent_two_iff {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent 2 B ↔
      ¬ IsPositivePowerOfTwo (B : ℝ) := by
  rw [isPositivePowerOfTwo_natCast_iff]
  constructor
  · intro hind
    rintro ⟨j, hj, hBj⟩
    apply hind j 1 (by omega) (by norm_num)
    simpa only [hBj, pow_one]
  · intro hnot p q _hp hq hpq
    have hdiv : B ∣ 2 ^ p := by
      rw [hpq]
      exact dvd_pow_self B hq.ne'
    obtain ⟨j, _hjp, hBj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    have hj : 1 ≤ j := by
      by_cases hj0 : j = 0
      · simp only [hj0, pow_zero] at hBj
        omega
      · omega
    exact hnot ⟨j, hj, hBj⟩

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.isPositivePowerOfTwo_natCast_iff
#print axioms LambertDigits.Pisot.Transfer.IsPositivePowerOfTwo.isIntegerBase
#print axioms LambertDigits.Pisot.Transfer.multiplicativelyIndependent_two_iff
