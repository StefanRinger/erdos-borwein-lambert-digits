import LambertDigits.NumberFields.Ideals.PrimitiveRootEmbeddings
import LambertDigits.NumberFields.Ideals.PrimeFrobenius
import LambertDigits.NumberFields.Ideals.IntegralPrimitive
import LambertDigits.NumberFields.Ideals.KummerDedekindRoots
import LambertDigits.NumberFields.Ideals.IdealPrimeValues

/-! # The common Frobenius counting identity

a single arithmetic Frobenius in a common Galois
field counts degree-one primes in every embedded number field. The finite
exceptional set depends only on the chosen integral primitive datum of
that subfield, so finitely many fields may be treated simultaneously.
-/

noncomputable section
open Polynomial NumberField LambertDigits.Applications.Classical
open scoped NumberField Classical

namespace LambertDigits.NumberFields.Ideals

attribute [local instance] Ideal.Quotient.field

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [IsGalois ℚ L]

/-- actual prime norm counts equal fixed embedding
counts for the same given arithmetic Frobenius.
-/
theorem idealNormCount_prime_eq_fixedEmbeddings
    (d : IntegralPrimitiveData K) {p : ℕ} (hp : p.Prime)
    (Q : IdealPrimesAbove L p) (σ : L ≃ₐ[ℚ] L)
    (hσ : IsArithFrobAt ℤ σ Q.1)
    (hindex : ¬ p ∣ RingOfIntegers.exponent d.θ)
    (hsep : ((minpoly ℤ d.θ).map (Int.castRingHom (ZMod p))).Separable) :
    idealNormCount K p = Nat.card {φ : K →ₐ[ℚ] L // σ • φ = φ} := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Q.1.IsMaximal := (inferInstance : Q.1.IsPrime).isMaximal (idealPrime_ne_bot L hp Q)
  letI : CharP ((𝓞 L) ⧸ Q.1) p := rationalPrime_residue_charP Q.1 p
  let f := minpoly ℤ d.θ
  have hf : f.Monic := minpoly.monic d.θ.isIntegral
  let ι := primeFieldInclusion (p := p) ((𝓞 L) ⧸ Q.1)
  have hcomp : ι.toRingHom.comp (Int.castRingHom (ZMod p)) =
      algebraMap ℤ ((𝓞 L) ⧸ Q.1) := by ext n; simp
  have hsepQ : (f.map (algebraMap ℤ ((𝓞 L) ⧸ Q.1))).Separable := by
    have h := hsep.map (f := ι.toRingHom)
    rw [Polynomial.map_map, hcomp] at h
    exact h
  calc
    idealNormCount K p =
        Nat.card {P : IdealPrimesAbove K p // P.1.inertiaDeg ℤ = 1} :=
      idealNormCount_prime_eq_card_degreeOne K hp
    _ = Nat.card (f.rootSet (ZMod p)) := degreeOnePrimes_card_eq_rootSet d.θ hindex
    _ = Nat.card {x : f.rootSet (𝓞 L) // σ • x = x} :=
      (frobeniusFixedRoots_card Q.1 f hf
        (integral_minpoly_splits_in_integers K L d.θ) hsepQ σ hσ
        (rationalPrime_residue_card Q.1 p)).symm
    _ = Nat.card {x : f.rootSet L // σ • x = x} :=
      Nat.card_congr (fixedIntegralRootsEquiv L f hf σ)
    _ = Nat.card {φ : K →ₐ[ℚ] L // σ • φ = φ} :=
      (Nat.card_congr (fixedEmbeddingsEquivIntegralPrimitiveRoots
        K L d.θ d.powerBasis d.gen_eq σ)).symm

/-- Explicit finite exceptions for the common-Frobenius moment argument. -/
def localFrobeniusExceptions (K : Type*) [Field K] [NumberField K] : Finset ℕ :=
  (RingOfIntegers.exponent (integralPrimitiveData K).θ).primeFactors ∪
    inseparableReductionPrimes (minpoly ℤ (integralPrimitiveData K).θ)

/-- the exact common-Frobenius formula outside a
proved finite exceptional set.
-/
theorem idealNormCount_prime_eq_fixedEmbeddings_of_not_mem
    {p : ℕ} (hp : p.Prime) (hgood : p ∉ localFrobeniusExceptions K)
    (Q : IdealPrimesAbove L p) (σ : L ≃ₐ[ℚ] L)
    (hσ : IsArithFrobAt ℤ σ Q.1) :
    idealNormCount K p = Nat.card {φ : K →ₐ[ℚ] L // σ • φ = φ} := by
  let d := integralPrimitiveData K
  apply idealNormCount_prime_eq_fixedEmbeddings K L d hp Q σ hσ
  · intro hd
    apply hgood
    apply Finset.mem_union_left
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, d.exponent_ne_zero⟩
  · apply separable_reduction_of_not_mem _ (minpoly.natDegree_pos d.θ.isIntegral)
      (integral_minpoly_map_separable K d.θ) hp
    intro hpbad
    exact hgood (Finset.mem_union_right _ hpbad)

/-- The chosen Frobenius of the common ambient field works simultaneously
for every subfield outside its explicit finite exceptional set. -/
theorem idealNormCount_prime_eq_fixedEmbeddings_primeFrobenius
    {p : ℕ} (hp : p.Prime) (hgood : p ∉ localFrobeniusExceptions K)
    (Q : IdealPrimesAbove L p) :
    idealNormCount K p =
      Nat.card {φ : K →ₐ[ℚ] L // primeFrobenius L hp Q • φ = φ} :=
  idealNormCount_prime_eq_fixedEmbeddings_of_not_mem K L hp hgood Q _
    (primeFrobenius_isArithFrobAt L hp Q)

end LambertDigits.NumberFields.Ideals
