import LambertDigits.NumberFields.Ideals.LocalFrobenius
import LambertDigits.NumberFields.Ideals.OrbitPrimeApproximation

/-! # Common Frobenius density for an arbitrary finite action

the orbit-field moment argument applies to every
finite action of a genuine Galois number field. An arithmetic count is
identified with that action at the same prime and the same Frobenius.
The resulting density therefore retains joint information, as required
when a fixed-point count is paired with a quadratic character.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators NumberField Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance 1100] IntermediateField.algebra'

namespace LambertDigits.NumberFields.Binary

variable (L X : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
  [Fintype X] [MulAction (L ≃ₐ[ℚ] L) X]

/-- The finite exceptional set for a specified action and tuple length. -/
def actionMomentExceptions (S : Finset ℕ) (k : ℕ) : Finset ℕ :=
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  S ∪ univ.biUnion (fun o => localFrobeniusExceptions (tupleOrbitField L X k o))

/-- A count identified with the common actual Frobenius has precisely
the arithmetic moments of the genuine tuple orbit fields. -/
theorem actionPrimeMoment_eq_orbit_sum
    (value : Nat.Primes → CountValue (Fintype.card X)) (S : Finset ℕ)
    (hcount : ∀ (p : Nat.Primes), (p : ℕ) ∉ S →
      ∀ Q : IdealPrimesAbove L p,
        (value p).val = fixedPointCount (L ≃ₐ[ℚ] L) X (primeFrobenius L p.property Q))
    (k : ℕ) (p : Nat.Primes) (hp : (p : ℕ) ∉ actionMomentExceptions L X S k) :
    letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
      Fintype.ofFinite _
    (value p).val ^ k =
      ∑ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X),
        idealNormCount (tupleOrbitField L X k o) p := by
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  let Q : IdealPrimesAbove L p :=
    idealPrimeEnumeration L p ⟨0, idealPrimeNumber_pos L p.property⟩
  let σ : L ≃ₐ[ℚ] L := primeFrobenius L p.property Q
  have hpS : (p : ℕ) ∉ S := fun h => hp (mem_union_left _ h)
  have hpfields (o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :
      (p : ℕ) ∉ localFrobeniusExceptions (tupleOrbitField L X k o) := by
    intro h
    exact hp (mem_union_right _ (mem_biUnion.mpr ⟨o, mem_univ o, h⟩))
  have hfields (o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :
      idealNormCount (tupleOrbitField L X k o) p =
        Nat.card (MulAction.fixedBy (tupleOrbitField L X k o →ₐ[ℚ] L) σ) :=
    idealNormCount_prime_eq_fixedEmbeddings_primeFrobenius
      (tupleOrbitField L X k o) L p.property (hpfields o) Q
  rw [hcount p hpS Q]
  simp_rw [hfields]
  exact fixedPointCount_pow_eq_sum_orbit_embeddings L X σ k

/-- Every power moment of a genuine common-Frobenius count has the
Burnside coefficient, including the zeroth moment. -/
theorem actionPrimeMoment_abelBound
    (value : Nat.Primes → CountValue (Fintype.card X)) (S : Finset ℕ)
    (hcount : ∀ (p : Nat.Primes), (p : ℕ) ∉ S →
      ∀ Q : IdealPrimesAbove L p,
        (value p).val = fixedPointCount (L ≃ₐ[ℚ] L) X (primeFrobenius L p.property Q))
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
      |primeCountMoment value s k -
        (tupleOrbitCount (L ≃ₐ[ℚ] L) X k : ℝ) * Real.log (1 / (s - 1))| ≤ C :=
  primeCountMoment_abelBound_of_orbit_fields L X value k
    (actionMomentExceptions L X S k)
    (actionPrimeMoment_eq_orbit_sum L X value S hcount k)

/-- the precise Abel density of every class in a
finite common-Frobenius action follows from actual orbit-field poles.
-/
theorem actionPrimeClass_abelBound
    (value : Nat.Primes → CountValue (Fintype.card X)) (S : Finset ℕ)
    (hcount : ∀ (p : Nat.Primes), (p : ℕ) ∉ S →
      ∀ Q : IdealPrimesAbove L p,
        (value p).val = fixedPointCount (L ≃ₐ[ℚ] L) X (primeFrobenius L p.property Q))
    (f : CountValue (Fintype.card X)) :
    PrimeAbelBound (primeCountClass value f)
      (fixedPointDistribution (L ≃ₐ[ℚ] L) X f) := by
  apply primeCountClass_abelBound_of_moments value
    (fixedPointDistribution (L ≃ₐ[ℚ] L) X)
  intro k
  simpa only [fixedPointDistribution_moment] using
    actionPrimeMoment_abelBound L X value S hcount k.val

/-- The harmonic version of the same genuine common-Frobenius law. -/
theorem actionPrimeClass_mertens
    (value : Nat.Primes → CountValue (Fintype.card X)) (S : Finset ℕ)
    (hcount : ∀ (p : Nat.Primes), (p : ℕ) ∉ S →
      ∀ Q : IdealPrimesAbove L p,
        (value p).val = fixedPointCount (L ≃ₐ[ℚ] L) X (primeFrobenius L p.property Q))
    (f : CountValue (Fintype.card X)) :
    LambertDigits.Resonance.ZeroBlocks.ActiveMertens (primeCountClass value f)
      (fixedPointDistribution (L ≃ₐ[ℚ] L) X f) :=
  activeMertens_of_primeAbelBound _ _
    (actionPrimeClass_abelBound L X value S hcount f)

#print axioms actionPrimeMoment_eq_orbit_sum
#print axioms actionPrimeMoment_abelBound
#print axioms actionPrimeClass_abelBound
#print axioms actionPrimeClass_mertens
end LambertDigits.NumberFields.Binary
