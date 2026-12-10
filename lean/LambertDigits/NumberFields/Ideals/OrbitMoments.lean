import LambertDigits.NumberFields.Ideals.OrbitEmbeddings
import LambertDigits.NumberFields.Ideals.IdealPrimeDivergence

/-! # The genuine number fields behind every tuple moment

The fields are fixed fields of stabilizers of actual ordered tuples.
Their fixed embedding counts sum to the corresponding power of the
original fixed-point count.
-/

noncomputable section
open Filter Finset
open scoped Classical BigOperators NumberField Topology
set_option backward.isDefEq.respectTransparency false
attribute [local instance 1100] IntermediateField.algebra'
namespace LambertDigits.NumberFields.Ideals

variable (L X : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
  [Fintype X] [MulAction (L ≃ₐ[ℚ] L) X]

/-- The actual field associated to one diagonal tuple orbit. -/
def tupleOrbitField (k : ℕ)
    (o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :
    IntermediateField ℚ L := orbitField o.out

/-- Every orbit field is a number field, including the field attached to
an empty tuple. -/
instance tupleOrbitField_numberField (k : ℕ)
    (o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :
    NumberField (tupleOrbitField L X k o) := inferInstance

/-- the exact pointwise moment identity for
fixed embeddings of the genuine intermediate fields.
-/
theorem fixedPointCount_pow_eq_sum_orbit_embeddings (σ : L ≃ₐ[ℚ] L) (k : ℕ) :
    letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
      Fintype.ofFinite _
    fixedPointCount (L ≃ₐ[ℚ] L) X σ ^ k =
      ∑ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X),
        Nat.card (MulAction.fixedBy (tupleOrbitField L X k o →ₐ[ℚ] L) σ) := by
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  rw [← card_fixed_tuples (L ≃ₐ[ℚ] L) X σ k, ← Nat.card_eq_fintype_card]
  calc
    _ = Nat.card (Σ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X),
        MulAction.fixedBy (tupleOrbitField L X k o →ₐ[ℚ] L) σ) :=
      Nat.card_congr (fixedByOrbitFieldsEquiv σ)
    _ = _ := Nat.card_sigma

/-- once a common actual Frobenius automorphism
counts all relevant degree-one primes, its pointwise arithmetic moment
is the sum over the actual orbit fields.
-/
theorem idealPrimeMoment_eq_orbit_sum (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (σ : L ≃ₐ[ℚ] L) (k : ℕ)
    (hK : LambertDigits.Applications.Classical.idealNormCount K p = fixedPointCount (L ≃ₐ[ℚ] L) X σ)
    (hfields : ∀ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X),
      LambertDigits.Applications.Classical.idealNormCount (tupleOrbitField L X k o) p =
        Nat.card (MulAction.fixedBy (tupleOrbitField L X k o →ₐ[ℚ] L) σ)) :
    letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
      Fintype.ofFinite _
    LambertDigits.Applications.Classical.idealNormCount K p ^ k =
      ∑ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X),
        LambertDigits.Applications.Classical.idealNormCount (tupleOrbitField L X k o) p := by
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  simp_rw [hfields]
  rw [hK]
  exact fixedPointCount_pow_eq_sum_orbit_embeddings L X σ k

/-- The sum of the actual first-prime Dirichlet series of the orbit fields. -/
def orbitFieldPrimeSum (k : ℕ) (s : ℝ) : ℝ :=
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  ∑ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X),
    idealPrimeDirichletSum (tupleOrbitField L X k o) s

/-- the simple poles of the genuine orbit fields
give exactly the number of tuple orbits as logarithmic coefficient.
-/
theorem orbitFieldPrimeSum_abelBound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
      |orbitFieldPrimeSum L X k s -
        (tupleOrbitCount (L ≃ₐ[ℚ] L) X k : ℝ) * Real.log (1 / (s - 1))| ≤ C := by
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  choose C hC hbound using fun o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X) =>
    idealPrimeDirichletSum_abelBound (tupleOrbitField L X k o)
  refine ⟨∑ o, C o, sum_nonneg (fun o _ => hC o), ?_⟩
  have hall := Filter.eventually_all.mpr hbound
  filter_upwards [hall] with s hs
  change |(∑ o, idealPrimeDirichletSum (tupleOrbitField L X k o) s) -
    (tupleOrbitCount (L ≃ₐ[ℚ] L) X k : ℝ) * Real.log (1 / (s - 1))| ≤ _
  have hc : (tupleOrbitCount (L ≃ₐ[ℚ] L) X k : ℝ) * Real.log (1 / (s - 1)) =
      ∑ _o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X),
        Real.log (1 / (s - 1)) := by
    simp only [sum_const, card_univ, nsmul_eq_mul, tupleOrbitCount,
      Nat.card_eq_fintype_card]
  rw [hc, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun o _ => hs o))

#print axioms fixedPointCount_pow_eq_sum_orbit_embeddings
#print axioms orbitFieldPrimeSum_abelBound
end LambertDigits.NumberFields.Ideals
