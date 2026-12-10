import LambertDigits.NumberFields.Ideals.Embeddings
import LambertDigits.NumberFields.Ideals.IdealPrimeValues
import LambertDigits.NumberFields.Ideals.MomentsPrime

/-! # The concrete splitting-field context for the prime moments

The generating polynomial, splitting field, actual embedding of the
original number field, and bounded prime count are all constructed here.
The algebra structure on the splitting field over the original field is
provided explicitly, so a caller can install the chosen tower locally.
-/
noncomputable section
open Polynomial LambertDigits.Applications.Classical
open scoped Classical
namespace LambertDigits.NumberFields.Ideals

variable (K : Type*) [Field K] [NumberField K]

/-- The actual splitting field of the chosen generating polynomial is a number field. -/
instance fieldSplittingFieldNumberField : NumberField (FieldSplittingField K) :=
  NumberField.of_module_finite ℚ (FieldSplittingField K)

/-- The actual splitting field is normal and separable over the rationals. -/
instance fieldSplittingFieldIsGalois : IsGalois ℚ (FieldSplittingField K) where

/-- The root set has the absolute degree as its actual finite cardinality. -/
theorem fieldRoots_fintypeCard : Fintype.card (FieldRoots K) = Module.finrank ℚ K := by
  simpa only [Nat.card_eq_fintype_card] using fieldRoots_card K

/-- The chosen generating polynomial has a root in its actual splitting field. -/
theorem fieldRoots_nonempty : Nonempty (FieldRoots K) := by
  apply Fintype.card_pos_iff.mp
  rw [fieldRoots_fintypeCard]
  exact Module.finrank_pos

/-- One actual root is chosen only to install a concrete extension tower. -/
def chosenFieldRoot : FieldRoots K := Classical.choice (fieldRoots_nonempty K)

/-- The original number field embeds into the actual splitting field of
its primitive minimal polynomial. -/
def fieldEmbedding : K →ₐ[ℚ] FieldSplittingField K :=
  (embeddingsEquivRoots K (FieldSplittingField K) (fieldPowerBasis K)).symm
    (chosenFieldRoot K)

/-- The embedding really sends the chosen primitive generator to the chosen root. -/
theorem fieldEmbedding_gen :
    fieldEmbedding K (fieldPowerBasis K).gen = (chosenFieldRoot K : FieldSplittingField K) := by
  have h := (embeddingsEquivRoots K (FieldSplittingField K) (fieldPowerBasis K)).apply_symm_apply
    (chosenFieldRoot K)
  exact congrArg Subtype.val h

/-- The explicit algebra structure supplied by the actual field embedding. -/
@[instance_reducible] def fieldExtensionAlgebra : Algebra K (FieldSplittingField K) :=
  (fieldEmbedding K).toRingHom.toAlgebra

/-- The chosen algebra structure gives the genuine rational extension tower. -/
theorem fieldExtensionTower :
    letI : Algebra K (FieldSplittingField K) := fieldExtensionAlgebra K
    IsScalarTower ℚ K (FieldSplittingField K) := by
  letI : Algebra K (FieldSplittingField K) := fieldExtensionAlgebra K
  exact IsScalarTower.of_algebraMap_eq' (fieldEmbedding K).comp_algebraMap.symm

/-- The installed algebra map is exactly the constructed primitive-root embedding. -/
theorem fieldExtension_algebraMap :
    letI : Algebra K (FieldSplittingField K) := fieldExtensionAlgebra K
    algebraMap K (FieldSplittingField K) = (fieldEmbedding K).toRingHom := rfl

/-- the actual prime ideal count, with the exact
root-set cardinality as its finite upper bound. Ramified primes retain their actual count.
-/
def idealRootPrimeCount (p : Nat.Primes) : CountValue (Fintype.card (FieldRoots K)) :=
  ⟨idealNormCount K (p : ℕ), by
    rw [fieldRoots_fintypeCard]
    exact Nat.lt_succ_of_le (idealNormCount_prime_le_degree K p.property)⟩

@[simp] theorem idealRootPrimeCount_val (p : Nat.Primes) :
    (idealRootPrimeCount K p).val = idealNormCount K (p : ℕ) := rfl

/-- The count-class definition is the literal prime ideal count condition. -/
theorem idealRootPrimeCount_class (f : CountValue (Fintype.card (FieldRoots K))) :
    primeCountClass (idealRootPrimeCount K) f =
      {p | p.Prime ∧ idealNormCount K p = f.val} := by
  ext p
  constructor
  · rintro ⟨hp, he⟩
    exact ⟨hp, congrArg Fin.val he⟩
  · rintro ⟨hp, he⟩
    exact ⟨hp, Fin.ext he⟩

/-- The active class with coefficient value `b+2` corresponds to count `b+1`. -/
def activeCountIndex (b : Fin (Module.finrank ℚ K)) :
    CountValue (Fintype.card (FieldRoots K)) :=
  ⟨b.val + 1, by rw [fieldRoots_fintypeCard]; omega⟩

@[simp] theorem activeCountIndex_val (b : Fin (Module.finrank ℚ K)) :
    (activeCountIndex K b).val = b.val + 1 := rfl

/-- The arithmetic active class is exactly the extracted count class
with the finite ramified-prime set removed. -/
theorem idealPrimeClass_eq_countClass_outside (b : Fin (Module.finrank ℚ K)) :
    idealPrimeClass K b =
      {p | p ∈ primeCountClass (idealRootPrimeCount K) (activeCountIndex K b) ∧
        p ∉ idealRamifiedPrimes K} := by
  rw [idealRootPrimeCount_class]
  ext p
  simp only [idealPrimeClass, Set.mem_setOf_eq, activeCountIndex_val]
  tauto

set_option backward.isDefEq.respectTransparency false in
/-- The finite-distribution count is the actual root count used by the paper. -/
theorem rootFixedCount_eq_fixedPointCount (σ : FieldGaloisGroup K) :
    rootFixedCount (fieldPolynomial K) σ =
      fixedPointCount (FieldGaloisGroup K) (FieldRoots K) σ := by
  letI : DecidableEq (FieldRoots K) := Classical.decEq _
  unfold rootFixedCount fixedPointCount
  exact Nat.card_eq_fintype_card

/-- The extracted count class is positive precisely when its actual
prime coefficient occurs in the root-action value set. -/
theorem active_fixedPointDistribution_pos_iff (b : Fin (Module.finrank ℚ K)) :
    0 < fixedPointDistribution (FieldGaloisGroup K) (FieldRoots K) (activeCountIndex K b) ↔
      idealPrimeValue K b ∈ valueSet K := by
  rw [fixedPointDistribution_pos_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    apply mem_activeRootValues.mpr
    refine ⟨σ, ?_, ?_⟩
    · rw [rootFixedCount_eq_fixedPointCount, hσ, activeCountIndex_val]
      omega
    · rw [rootFixedCount_eq_fixedPointCount, hσ, activeCountIndex_val]
      simp only [idealPrimeValue]
      omega
  · intro hb
    obtain ⟨σ, _, hσ⟩ := mem_activeRootValues.mp hb
    refine ⟨σ, ?_⟩
    rw [rootFixedCount_eq_fixedPointCount] at hσ
    change fixedPointCount (FieldGaloisGroup K) (FieldRoots K) σ = b.val + 1
    change 1 + fixedPointCount (FieldGaloisGroup K) (FieldRoots K) σ = b.val + 2 at hσ
    omega

#print axioms fieldEmbedding
#print axioms fieldExtensionTower
#print axioms idealPrimeClass_eq_countClass_outside
#print axioms active_fixedPointDistribution_pos_iff
end LambertDigits.NumberFields.Ideals
