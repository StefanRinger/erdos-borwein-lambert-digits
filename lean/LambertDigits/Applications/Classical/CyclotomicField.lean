import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! # The actual number fields in Corollary

The fields are Mathlib's concrete cyclotomic fields over `ℚ`. The number-field
and Galois properties, as well as the degrees, are obtained from the existing
theory. In particular, the degree formula is not postulated as an application
hypothesis.
-/

noncomputable section
open scoped Cyclotomic

namespace LambertDigits.Applications.Classical

/-- A concrete model of the Gaussian number field `ℚ(i)`. -/
abbrev GaussianNumberField := CyclotomicField 4 ℚ

/-- The concrete cyclotomic number field `ℚ(ζ_ℓ)`. -/
abbrev PrimeCyclotomicNumberField (ℓ : ℕ) := CyclotomicField ℓ ℚ

/-- Transport the existing cyclotomic instance to the canonical rational algebra. -/
instance cyclotomicNumberField_isCyclotomicExtension (n : ℕ) :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := by
  convert CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero n ℚ using 1
  · rfl

/-- Cyclotomic extensions of `ℚ` are genuinely Galois. -/
instance cyclotomicNumberField_isGalois (n : ℕ) :
    IsGalois ℚ (CyclotomicField n ℚ) :=
  IsCyclotomicExtension.isGalois {n} ℚ (CyclotomicField n ℚ)

/-- The concrete field degree is Euler's totient, for positive conductor. -/
theorem cyclotomicNumberField_finrank {n : ℕ} (hn : 0 < n) :
    Module.finrank ℚ (CyclotomicField n ℚ) = n.totient := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact IsCyclotomicExtension.finrank (CyclotomicField n ℚ)
    (Polynomial.cyclotomic.irreducible_rat hn)

/-- The Gaussian field has degree two. -/
theorem gaussianNumberField_finrank : Module.finrank ℚ GaussianNumberField = 2 := by
  rw [cyclotomicNumberField_finrank (by decide : 0 < (4 : ℕ))]
  change Nat.totient (2 ^ 2) = 2
  rw [Nat.totient_prime_pow Nat.prime_two (by decide : 0 < (2 : ℕ))]
  rfl

/-- The prime cyclotomic field has its actual degree `ℓ-1`. -/
theorem primeCyclotomicNumberField_finrank {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Module.finrank ℚ (PrimeCyclotomicNumberField ℓ) = ℓ - 1 := by
  rw [cyclotomicNumberField_finrank hℓ.pos, Nat.totient_prime hℓ]

/-- The prime value `d+1` for the Gaussian field is exactly three. -/
theorem gaussianNumberField_degree_add_one :
    Module.finrank ℚ GaussianNumberField + 1 = 3 := by
  rw [gaussianNumberField_finrank]

/-- For prime conductor, the prime value `d+1` is exactly the conductor. -/
theorem primeCyclotomicNumberField_degree_add_one {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Module.finrank ℚ (PrimeCyclotomicNumberField ℓ) + 1 = ℓ := by
  rw [primeCyclotomicNumberField_finrank hℓ]
  exact Nat.sub_add_cancel hℓ.one_lt.le

/-- An odd prime cannot be a positive power of two. -/
theorem oddPrime_not_two_power {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ∃ r : ℕ, 1 ≤ r ∧ p = 2 ^ r := by
  rintro ⟨r, _hr, hpow⟩
  exact hp2 (hp.pow_eq_iff.mp hpow.symm).1.symm

/-- Two is not a positive power of an odd prime. -/
theorem two_not_oddPrime_power {p : ℕ} (_hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ∃ r : ℕ, 1 ≤ r ∧ 2 = p ^ r := by
  rintro ⟨r, _hr, hpow⟩
  exact hp2 (Nat.prime_two.pow_eq_iff.mp hpow.symm).1

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.cyclotomicNumberField_isGalois
#print axioms LambertDigits.Applications.Classical.cyclotomicNumberField_finrank
#print axioms LambertDigits.Applications.Classical.gaussianNumberField_finrank
#print axioms LambertDigits.Applications.Classical.primeCyclotomicNumberField_finrank
