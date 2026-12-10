import LambertDigits.NumberFields.Binary.JointMismatch
import LambertDigits.NumberFields.Binary.QuadraticRestrictionPrimes
import LambertDigits.NumberFields.Binary.PrimeData

/-! # The joint count distribution of the actual original and quadratic fields -/
noncomputable section
open LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LambertDigits.NumberFields.Binary

variable (F L : Type*) [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] [IsScalarTower ℚ F L] [IsGalois ℚ L]

/-- The literal prime-ideal count with the ambient embedding cardinality as bound. -/
def idealEmbeddingPrimeCount (p : Nat.Primes) : CountValue (Fintype.card (F →ₐ[ℚ] L)) :=
  ⟨idealNormCount F p, by
    rw [← Nat.card_eq_fintype_card, embeddings_card_eq_degree F L]
    exact Nat.lt_succ_of_le (idealNormCount_prime_le_degree F p.property)⟩

theorem idealEmbeddingPrimeCount_frobenius (p : Nat.Primes)
    (hp : (p : ℕ) ∉ localFrobeniusExceptions F) (Q : IdealPrimesAbove L p) :
    (idealEmbeddingPrimeCount F L p).val =
      fixedPointCount (L ≃ₐ[ℚ] L) (F →ₐ[ℚ] L) (primeFrobenius L p.property Q) := by
  simpa only [idealEmbeddingPrimeCount, fixedPointCount, ← Nat.card_eq_fintype_card,
    MulAction.fixedBy, Function.IsFixedPt, Set.coe_ofPred]
    using idealNormCount_prime_eq_fixedEmbeddings_primeFrobenius F L p.property hp Q

variable (K : Type*) [Field K] [NumberField K]

/-- The actual root count is evaluated at any common Frobenius, not just
the originally chosen prime above the rational prime. -/
theorem idealRootPrimeCount_common_frobenius (p : Nat.Primes)
    (hp : (p : ℕ) ∉ localFrobeniusExceptions K)
    (Q : IdealPrimesAbove (FieldSplittingField K) p) :
    (idealRootPrimeCount K p).val =
      fixedPointCount (FieldGaloisGroup K) (FieldRoots K)
        (primeFrobenius (FieldSplittingField K) p.property Q) := by
  letI : Algebra K (FieldSplittingField K) := fieldExtensionAlgebra K
  letI : IsScalarTower ℚ K (FieldSplittingField K) := fieldExtensionTower K
  calc
    _ = Nat.card {φ : K →ₐ[ℚ] FieldSplittingField K //
        primeFrobenius (FieldSplittingField K) p.property Q • φ = φ} :=
      idealNormCount_prime_eq_fixedEmbeddings_primeFrobenius K (FieldSplittingField K)
        p.property hp Q
    _ = rootFixedCount (fieldPolynomial K)
        (primeFrobenius (FieldSplittingField K) p.property Q) :=
      (field_rootFixedCount_eq_fixedEmbeddings K _).symm
    _ = _ := rootFixedCount_eq_fixedPointCount K _

end LambertDigits.NumberFields.Binary
