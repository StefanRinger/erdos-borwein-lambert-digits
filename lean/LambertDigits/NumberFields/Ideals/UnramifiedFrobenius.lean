import LambertDigits.NumberFields.Ideals.UnramifiedFrobeniusEmbeddings
import LambertDigits.NumberFields.Ideals.PrimeHomIdeals
import LambertDigits.NumberFields.Ideals.FieldContext

/-! # The unramified Frobenius formula with no order-index exception

`r_K(p)` is exactly the number of
roots fixed by the arithmetic Frobenius at every `p ∤ discr K`. The
ambient splitting field and its root action are those of `RootValues`.
-/

noncomputable section
open NumberField LambertDigits.Applications.Classical
open scoped NumberField Classical

namespace LambertDigits.NumberFields.Ideals

section CommonField

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [Normal ℚ L]

/-- The common actual Frobenius
counts prime-norm ideals at every prime unramified in the source field.
-/
theorem idealNormCount_prime_eq_fixedEmbeddings_of_not_dvd_discr
    {p : ℕ} (hp : p.Prime) (Q : IdealPrimesAbove L p)
    (σ : L ≃ₐ[ℚ] L) (hσ : IsArithFrobAt ℤ σ Q.1)
    (hdiscr : ¬ (p : ℤ) ∣ discr K) :
    idealNormCount K p = Nat.card {φ : K →ₐ[ℚ] L // σ • φ = φ} := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (idealNormCount_prime_eq_integerHoms K).trans
    (fixedEmbeddings_card_eq_integerHoms K L hp Q σ hσ hdiscr).symm

end CommonField

variable (K : Type*) [Field K] [NumberField K]

/-- A prime above a rational prime in the actual splitting field. -/
def fieldPrimeAbove (p : Nat.Primes) : IdealPrimesAbove (FieldSplittingField K) p :=
  idealPrimeEnumeration (FieldSplittingField K) p
    ⟨0, idealPrimeNumber_pos (FieldSplittingField K) p.property⟩

/-- An actual arithmetic Frobenius in the root-action Galois group. -/
def fieldFrobenius (p : Nat.Primes) : FieldGaloisGroup K :=
  primeFrobenius (FieldSplittingField K) p.property (fieldPrimeAbove K p)

theorem fieldFrobenius_isArithFrobAt (p : Nat.Primes) :
    IsArithFrobAt ℤ (fieldFrobenius K p) (fieldPrimeAbove K p).1 :=
  primeFrobenius_isArithFrobAt (FieldSplittingField K) p.property (fieldPrimeAbove K p)

/-- The number of prime ideals of
norm `p` equals the literal fixed-root count of the actual Frobenius,
including unramified primes dividing any chosen primitive-order index.
-/
theorem idealNormCount_prime_eq_rootFixedCount
    (p : Nat.Primes) (hdiscr : ¬ ((p : ℕ) : ℤ) ∣ discr K) :
    idealNormCount K p = rootFixedCount (fieldPolynomial K) (fieldFrobenius K p) := by
  letI := fieldExtensionAlgebra K
  letI := fieldExtensionTower K
  rw [field_rootFixedCount_eq_fixedEmbeddings]
  exact idealNormCount_prime_eq_fixedEmbeddings_of_not_dvd_discr
    K (FieldSplittingField K) p.property (fieldPrimeAbove K p)
    (fieldFrobenius K p) (fieldFrobenius_isArithFrobAt K p) hdiscr

/-- The same exact formula in the finite ramified-prime convention of
the multiplicative class, with all unramified primes included. -/
theorem idealNormCount_prime_eq_rootFixedCount_of_unramified
    (p : Nat.Primes) (hnot : (p : ℕ) ∉ idealRamifiedPrimes K) :
    idealNormCount K p = rootFixedCount (fieldPolynomial K) (fieldFrobenius K p) := by
  apply idealNormCount_prime_eq_rootFixedCount K p
  intro hd
  apply hnot
  exact Nat.mem_primeFactors.mpr ⟨p.property, Int.natCast_dvd.mp hd,
    Int.natAbs_ne_zero.mpr (discr_ne_zero K)⟩

end LambertDigits.NumberFields.Ideals
