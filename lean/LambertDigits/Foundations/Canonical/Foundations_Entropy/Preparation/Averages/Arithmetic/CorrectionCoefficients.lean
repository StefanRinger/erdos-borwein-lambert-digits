import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.CorrectionSummability
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.DivisorTransform

/-! # Natural-number coefficients of the prime-power correction

Proposition indexes its correction by primes and exponents at least two.
Unique prime-power factorization embeds those indices into the natural numbers,
so the existing general Lambert zero-entropy theorem applies to literal integer
coefficients indexed by `q`.
-/

open Finset

namespace LambertDigits.Averages

/-- The prime-power modulus of a correction index, with exponent at least two. -/
def correctionModulus (v : Nat.Primes × ℕ) : ℕ := (v.1 : ℕ) ^ (v.2 + 2)

/-- Correction moduli are at least four, so they satisfy the Lambert lower cutoff. -/
theorem four_le_correctionModulus (v : Nat.Primes × ℕ) : 4 ≤ correctionModulus v := by
  calc 4 = (2 : ℕ) ^ 2 := by norm_num
    _ ≤ 2 ^ (v.2 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ (v.1 : ℕ) ^ (v.2 + 2) := Nat.pow_le_pow_left v.1.prop.two_le _

/-- Distinct prime/exponent correction indices give distinct moduli. -/
theorem correctionModulus_injective : Function.Injective correctionModulus := by
  rintro ⟨p, k⟩ ⟨q, l⟩ h
  have hfac := congrArg Nat.primeFactors h
  simp only [correctionModulus, Nat.primeFactors_prime_pow (by omega : k + 2 ≠ 0) p.prop,
    Nat.primeFactors_prime_pow (by omega : l + 2 ≠ 0) q.prop] at hfac
  have hpq : p = q := Subtype.ext (singleton_injective hfac)
  subst q
  have hkl := Nat.pow_right_injective p.prop.two_le h
  have hkl' : k = l := by omega
  subst l
  rfl

/-- The coefficient sequence of the Lambert correction in Proposition.
It is zero away from prime powers of exponent at least two.
-/
noncomputable def correctionCoefficients (f : ℕ → ℤ) : ℕ → ℤ :=
  Function.extend correctionModulus
    (fun v : Nat.Primes × ℕ => primePowerCorrection f v.1 (v.2 + 2)) (fun _ => 0)

/-- The natural-number correction coefficient recovers the original prime-power coefficient. -/
theorem correctionCoefficients_modulus (f : ℕ → ℤ) (v : Nat.Primes × ℕ) :
    correctionCoefficients f (correctionModulus v) = primePowerCorrection f v.1 (v.2 + 2) :=
  correctionModulus_injective.extend_apply _ _ v

/-- No artificial coefficients occur outside the correction prime-power image. -/
theorem correctionCoefficients_eq_zero (f : ℕ → ℤ) {q : ℕ}
    (hq : q ∉ Set.range correctionModulus) : correctionCoefficients f q = 0 :=
  Function.extend_apply' _ _ q hq

/-- Every coefficient below the Lambert cutoff vanishes, as required by the relevant section.
-/
theorem correctionCoefficients_eq_zero_of_lt_four (f : ℕ → ℤ) {q : ℕ} (hq : q < 4) :
    correctionCoefficients f q = 0 := by
  apply correctionCoefficients_eq_zero
  rintro ⟨v, rfl⟩
  exact (not_lt_of_ge (four_le_correctionModulus v)) hq

/-- The exact reciprocal-weight summability hypothesis of Lemma holds for
the natural-number correction coefficients.
-/
theorem summable_correctionCoefficients {f : ℕ → ℤ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : PrimePowerBound f M) :
    Summable (fun q : ℕ => |(correctionCoefficients f q : ℝ)| / q) := by
  apply (correctionModulus_injective.summable_iff (fun q hq => ?_)).mp
  · exact (summable_primePowerCorrection hM0 hM).congr fun v => by
      change |(primePowerCorrection f v.1 (v.2 + 2) : ℝ)| / (v.1 : ℝ) ^ (v.2 + 2) =
        |(correctionCoefficients f (correctionModulus v) : ℝ)| / correctionModulus v
      rw [correctionCoefficients_modulus]
      simp only [correctionModulus, Nat.cast_pow]
  · rw [correctionCoefficients_eq_zero f hq]
    simp

/-- The Lambert correction series is absolutely convergent in every base at least two. -/
theorem summable_norm_correctionLambertTerm {f : ℕ → ℤ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : PrimePowerBound f M) {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun q : ℕ => ‖lambertTerm B (correctionCoefficients f) q‖) :=
  (summable_lambertTerm hB (summable_correctionCoefficients hM0 hM)).norm

end LambertDigits.Averages
