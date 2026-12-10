

import LambertDigits.Applications.Classical.GaussIntegers
import LambertDigits.Applications.Classical.IdealsMStarDefinitions
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Algebra.Prime.Lemmas

noncomputable section
open Finset Filter LambertDigits.Applications.Classical
open scoped BigOperators Classical Topology NumberField
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Applications.Extensions

/-- Paper: prime:modfour (Equation (the corresponding statement)), the actual discriminant
of the concrete Gaussian number field.
-/
theorem gaussianFieldDiscriminant : NumberField.discr GaussianNumberField = -4 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := IsCyclotomicExtension.Rat.discr_prime_pow
    (p := 2) (k := 2) (K := GaussianNumberField)
  rw [Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < (2 : ℕ))] at h
  norm_num at h
  exact h

/-- Paper: prime:modfour (Equation (the corresponding statement)), the actual finite ramification
set is precisely the single rational prime two.
-/
theorem gaussianRamifiedPrimes : idealRamifiedPrimes GaussianNumberField = {2} := by
  rw [idealRamifiedPrimes, gaussianFieldDiscriminant]
  change ((2 : ℕ) ^ 2).primeFactors = {2}
  exact Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) Nat.prime_two

/-- Paper: prime:modfour (Equation (the corresponding statement)), prime elements are transported
through the actual ring-of-integers equivalence.
-/
theorem gaussianIntegerPrimeCastIff (p : ℕ) (hp : p.Prime) :
    Prime (p : 𝓞 GaussianNumberField) ↔ p % 4 = 3 := by
  letI : Fact p.Prime := ⟨hp⟩
  have he : Prime (gaussianIntegersEquiv (p : GaussianInt)) ↔ Prime (p : GaussianInt) :=
    MulEquiv.prime_iff gaussianIntegersEquiv
  simpa only [map_natCast] using
    he.trans (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p)

/-- Equal nonzero norms force equality for nested Gaussian integer ideals.
This uses only ideal divisibility and multiplicativity of the absolute norm. -/
theorem gaussianIdealEqOfLeNorm {I J : Ideal (𝓞 GaussianNumberField)}
    (hIJ : I ≤ J) (hnorm : I.absNorm = J.absNorm) (hJ : J ≠ ⊥) : I = J := by
  obtain ⟨L, hL⟩ := (Ideal.dvd_iff_le.mpr hIJ : J ∣ I)
  have hJnorm : J.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hJ
  rw [hL, map_mul] at hnorm
  have hLnorm : L.absNorm = 1 :=
    mul_left_cancel₀ hJnorm (by simpa only [mul_one] using hnorm)
  have hLtop : L = ⊤ := Ideal.absNorm_eq_one_iff.mp hLnorm
  simpa only [hLtop, Ideal.mul_top] using hL

/-- The principal ideal of a rational prime has its actual degree-two norm. -/
theorem gaussianRationalPrincipalNorm (p : ℕ) :
    (Ideal.span ({(p : 𝓞 GaussianNumberField)} : Set (𝓞 GaussianNumberField))).absNorm = p ^ 2 := by
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank,
    gaussianNumberField_finrank]

/-- A prime ideal above p contains the genuine principal ideal (p). -/
theorem gaussianPrincipalLePrimeAbove (p : ℕ) (P : IdealPrimesAbove GaussianNumberField p) :
    Ideal.span ({(p : 𝓞 GaussianNumberField)} : Set (𝓞 GaussianNumberField)) ≤ P.1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  have hm : (p : ℤ) ∈ Ideal.span ({(p : ℤ)} : Set ℤ) :=
    Ideal.subset_span (by simp)
  have hp := (Ideal.mem_of_liesOver P.1 (Ideal.span ({(p : ℤ)} : Set ℤ)) (p : ℤ)).mp hm
  simpa only [map_natCast] using hp

/-- Every actual residue degree in the Gaussian field lies between one and two. -/
theorem gaussianPrimeWeightBounds (p : ℕ) (hp : p.Prime)
    (P : IdealPrimesAbove GaussianNumberField p) :
    1 ≤ idealPrimeWeight GaussianNumberField p P ∧
      idealPrimeWeight GaussianNumberField p P ≤ 2 := by
  refine ⟨idealPrimeWeight_pos GaussianNumberField p P, ?_⟩
  have hsum : idealPrimeWeight GaussianNumberField p P ≤
      ∑ Q : IdealPrimesAbove GaussianNumberField p, idealPrimeWeight GaussianNumberField p Q :=
    Finset.single_le_sum (fun Q _ => Nat.zero_le _) (mem_univ P)
  have htotal := idealPrimeWeight_sum_le GaussianNumberField hp
  rw [gaussianNumberField_finrank] at htotal
  exact hsum.trans htotal

/-- Paper: prime:modfour (Equation (the corresponding statement)), in degree two all actual
residue degrees are one precisely when the rational prime is reducible
as a Gaussian integer. The ramified prime is excluded separately below.
-/
theorem gaussianAllResidueDegreesOneIff (p : ℕ) (hp : p.Prime) :
    (∀ P : IdealPrimesAbove GaussianNumberField p,
      idealPrimeWeight GaussianNumberField p P = 1) ↔
      ¬ Prime (p : 𝓞 GaussianNumberField) := by
  have hpcast : (p : 𝓞 GaussianNumberField) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · intro hall hprime
    let J : Ideal (𝓞 GaussianNumberField) := Ideal.span {(p : 𝓞 GaussianNumberField)}
    have hJprime : J.IsPrime := (Ideal.span_singleton_prime hpcast).mpr hprime
    have hJbot : J ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hpcast
    have hJmax := hJprime.isMaximal hJbot
    have hnonempty : Nonempty (IdealPrimesAbove GaussianNumberField p) :=
      Fintype.card_pos_iff.mp (idealPrimeNumber_pos GaussianNumberField hp)
    obtain ⟨P⟩ := hnonempty
    have hJP : J = P.1 := hJmax.eq_of_le
      (inferInstance : P.1.IsPrime).ne_top (gaussianPrincipalLePrimeAbove p P)
    have hnorm := idealPrimeNorm_eq GaussianNumberField p P
    rw [hall P, pow_one, ← hJP] at hnorm
    change (Ideal.span {(p : 𝓞 GaussianNumberField)}).absNorm = p at hnorm
    rw [gaussianRationalPrincipalNorm] at hnorm
    nlinarith [hp.two_le]
  · intro hnot P
    obtain ⟨hpos, hle⟩ := gaussianPrimeWeightBounds p hp P
    by_contra hne
    have htwo : idealPrimeWeight GaussianNumberField p P = 2 := by omega
    have hnorm : (Ideal.span {(p : 𝓞 GaussianNumberField)}).absNorm = P.1.absNorm := by
      rw [gaussianRationalPrincipalNorm, idealPrimeNorm_eq, htwo]
    have hEq : Ideal.span {(p : 𝓞 GaussianNumberField)} = P.1 :=
      gaussianIdealEqOfLeNorm (gaussianPrincipalLePrimeAbove p P) hnorm
        (idealPrime_ne_bot GaussianNumberField hp P)
    apply hnot
    apply (Ideal.span_singleton_prime hpcast).mp
    rw [hEq]
    infer_instance

/-- Paper: prime:modfour (Equation (the corresponding statement)), exact algebraic identification
of the fully split rational primes of the concrete field Q(i).
-/
theorem gaussianCompletelySplitPrimes :
    idealCompletelySplitPrimes GaussianNumberField = {p : ℕ | p.Prime ∧ p % 4 = 1} := by
  ext p
  simp only [idealCompletelySplitPrimes, Set.mem_ofPred_eq, gaussianRamifiedPrimes,
    mem_singleton]
  constructor
  · rintro ⟨hp, hp2, hweights⟩
    have hnot := (gaussianAllResidueDegreesOneIff p hp).mp hweights
    have h3 : p % 4 ≠ 3 := fun hh => hnot ((gaussianIntegerPrimeCastIff p hp).mpr hh)
    have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hp1⟩
    refine ⟨hp, by omega, (gaussianAllResidueDegreesOneIff p hp).mpr ?_⟩
    intro hprime
    have h3 := (gaussianIntegerPrimeCastIff p hp).mp hprime
    omega

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.gaussianFieldDiscriminant
#print axioms LambertDigits.Applications.Extensions.gaussianRamifiedPrimes
#print axioms LambertDigits.Applications.Extensions.gaussianIntegerPrimeCastIff
#print axioms LambertDigits.Applications.Extensions.gaussianIdealEqOfLeNorm
#print axioms LambertDigits.Applications.Extensions.gaussianRationalPrincipalNorm
#print axioms LambertDigits.Applications.Extensions.gaussianPrincipalLePrimeAbove
#print axioms LambertDigits.Applications.Extensions.gaussianPrimeWeightBounds
#print axioms LambertDigits.Applications.Extensions.gaussianAllResidueDegreesOneIff
#print axioms LambertDigits.Applications.Extensions.gaussianCompletelySplitPrimes
