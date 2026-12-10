import LambertDigits.NumberFields.Ideals.FieldContext
import LambertDigits.NumberFields.Ideals.LocalFrobenius
import LambertDigits.NumberFields.Ideals.OrbitPrimeApproximation

/-! # The proved fixed-point-class density for every number field

A common actual Frobenius element counts all intermediate orbit fields
outside their finite combined exceptional set. Their simple zeta poles
supply every moment, and finite interpolation gives the precise harmonic
class density. No Chebotarev statement is assumed.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical BigOperators NumberField Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance 1100] IntermediateField.algebra'
namespace LambertDigits.NumberFields.Ideals

variable (K : Type*) [Field K] [NumberField K]

/-- The actual finite union of the exceptions of all fields in one moment. -/
def fieldMomentExceptions (k : ℕ) : Finset ℕ :=
  let L := FieldSplittingField K
  let X := FieldRoots K
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  localFrobeniusExceptions K ∪ univ.biUnion
    (fun o => localFrobeniusExceptions (tupleOrbitField L X k o))

/-- the actual prime ideal count moments equal
the orbit-field prime sums outside a proved finite exceptional set.
-/
theorem idealRootPrimeMoment_eq_orbit_sum (k : ℕ) (p : Nat.Primes)
    (hp : (p : ℕ) ∉ fieldMomentExceptions K k) :
    let L := FieldSplittingField K
    let X := FieldRoots K
    letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
      Fintype.ofFinite _
    (idealRootPrimeCount K p).val ^ k =
      ∑ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X),
        idealNormCount (tupleOrbitField L X k o) p := by
  let L := FieldSplittingField K
  let X := FieldRoots K
  letI : Algebra K L := fieldExtensionAlgebra K
  letI : IsScalarTower ℚ K L := fieldExtensionTower K
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  let Q : IdealPrimesAbove L p :=
    idealPrimeEnumeration L p ⟨0, idealPrimeNumber_pos L p.property⟩
  let σ : L ≃ₐ[ℚ] L := primeFrobenius L p.property Q
  have hpK : (p : ℕ) ∉ localFrobeniusExceptions K := by
    intro h
    exact hp (mem_union_left _ h)
  have hpfields (o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :
      (p : ℕ) ∉ localFrobeniusExceptions (tupleOrbitField L X k o) := by
    intro h
    exact hp (mem_union_right _ (mem_biUnion.mpr ⟨o, mem_univ o, h⟩))
  have hK : idealNormCount K p = fixedPointCount (L ≃ₐ[ℚ] L) X σ := by
    exact (idealNormCount_prime_eq_fixedEmbeddings_primeFrobenius K L p.property hpK Q).trans
      ((field_rootFixedCount_eq_fixedEmbeddings K σ).symm.trans
        (rootFixedCount_eq_fixedPointCount K σ))
  have hfields (o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :
      idealNormCount (tupleOrbitField L X k o) p =
        Nat.card (MulAction.fixedBy (tupleOrbitField L X k o →ₐ[ℚ] L) σ) := by
    exact idealNormCount_prime_eq_fixedEmbeddings_primeFrobenius
      (tupleOrbitField L X k o) L p.property (hpfields o) Q
  exact idealPrimeMoment_eq_orbit_sum L X K p σ k hK hfields

/-- all actual prime moments have the Burnside
coefficient with a bounded error; each comes from genuine zeta poles.
-/
theorem idealRootPrimeMoment_abelBound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
      |primeCountMoment (idealRootPrimeCount K) s k -
        (tupleOrbitCount (FieldGaloisGroup K) (FieldRoots K) k : ℝ) *
          Real.log (1 / (s - 1))| ≤ C :=
  primeCountMoment_abelBound_of_orbit_fields (FieldSplittingField K) (FieldRoots K)
    (idealRootPrimeCount K) k (fieldMomentExceptions K k)
    (idealRootPrimeMoment_eq_orbit_sum K k)

/-- the exact bounded-error Abel coefficient
of every genuine prime-count class is its root-action fixed-point fraction.
-/
theorem idealRootPrimeClass_abelBound
    (f : CountValue (Fintype.card (FieldRoots K))) :
    PrimeAbelBound (primeCountClass (idealRootPrimeCount K) f)
      (fixedPointDistribution (FieldGaloisGroup K) (FieldRoots K) f) := by
  apply primeCountClass_abelBound_of_moments (idealRootPrimeCount K)
    (fixedPointDistribution (FieldGaloisGroup K) (FieldRoots K))
  intro k
  simpa only [fixedPointDistribution_moment] using idealRootPrimeMoment_abelBound K k.val

/-- every actual prime-count class has precisely
the harmonic density of its fixed-point class in the splitting-field group.
-/
theorem idealRootPrimeClass_mertens
    (f : CountValue (Fintype.card (FieldRoots K))) :
    LambertDigits.Resonance.ZeroBlocks.ActiveMertens (primeCountClass (idealRootPrimeCount K) f)
      (fixedPointDistribution (FieldGaloisGroup K) (FieldRoots K) f) :=
  activeMertens_of_primeAbelBound _ _ (idealRootPrimeClass_abelBound K f)

#print axioms idealRootPrimeMoment_eq_orbit_sum
#print axioms idealRootPrimeMoment_abelBound
#print axioms idealRootPrimeClass_abelBound
#print axioms idealRootPrimeClass_mertens
end LambertDigits.NumberFields.Ideals
