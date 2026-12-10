import LambertDigits.NumberFields.Ideals.OrbitMoments
import LambertDigits.NumberFields.Ideals.MomentsExceptions

/-! # The finite-exception passage from orbit fields to prime moments

The actual sum of the orbit fields' prime Dirichlet series has the proved
simple-pole coefficient. A literal equality of prime counts outside a
finite set transfers that coefficient, with a fully bounded error.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical BigOperators NumberField Topology
set_option backward.isDefEq.respectTransparency false
attribute [local instance 1100] IntermediateField.algebra'
namespace LambertDigits.NumberFields.Ideals

variable (L X : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
  [Fintype X] [MulAction (L ≃ₐ[ℚ] L) X]

/-- The actual sum of the orbit fields' degree-one prime counts. -/
def orbitPrimeWeight (k : ℕ) (p : Nat.Primes) : ℝ :=
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  ∑ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X),
    (idealNormCount (tupleOrbitField L X k o) p : ℝ)

/-- A fixed finite bound for the complete orbit-field prime weight. -/
def orbitPrimeBound (k : ℕ) : ℝ :=
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  ∑ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X),
    (Module.finrank ℚ (tupleOrbitField L X k o) : ℝ)

theorem orbitPrimeBound_nonneg (k : ℕ) : 0 ≤ orbitPrimeBound L X k := by
  unfold orbitPrimeBound
  exact sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem orbitPrimeWeight_abs_le (k : ℕ) (p : Nat.Primes) :
    |orbitPrimeWeight L X k p| ≤ orbitPrimeBound L X k := by
  unfold orbitPrimeWeight orbitPrimeBound
  rw [abs_of_nonneg (sum_nonneg (fun _ _ => Nat.cast_nonneg _))]
  exact sum_le_sum (fun o _ => Nat.cast_le.mpr
    (idealNormCount_prime_le_degree (tupleOrbitField L X k o) p.property))

/-- The genuine weighted prime series equals the finite sum of the
actual orbit-field series, with summability proved term by term. -/
theorem orbitPrimeWeight_dirichlet_eq (k : ℕ) {s : ℝ} (hs : 1 < s) :
    primeWeightedDirichletSum (orbitPrimeWeight L X k) s = orbitFieldPrimeSum L X k s := by
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  unfold primeWeightedDirichletSum orbitPrimeWeight orbitFieldPrimeSum
  simp_rw [sum_mul]
  exact Summable.tsum_finsetSum (fun o _ =>
    idealPrimeDirichletTerm_summable (tupleOrbitField L X k o) hs)

/-- the exact bounded-error prime moment follows
from equality with the actual orbit fields away from finitely many primes.
-/
theorem primeCountMoment_abelBound_of_orbit_fields
    (value : Nat.Primes → CountValue (Fintype.card X)) (k : ℕ) (S : Finset ℕ)
    (hcounts : ∀ p : Nat.Primes, (p : ℕ) ∉ S →
      letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
        Fintype.ofFinite _
      (value p).val ^ k =
        ∑ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X),
          idealNormCount (tupleOrbitField L X k o) p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
      |primeCountMoment value s k -
        (tupleOrbitCount (L ≃ₐ[ℚ] L) X k : ℝ) * Real.log (1 / (s - 1))| ≤ C := by
  letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → X)) :=
    Fintype.ofFinite _
  let M : ℝ := (Fintype.card X : ℝ) ^ k
  let N := orbitPrimeBound L X k
  have hM : 0 ≤ M := by positivity
  have hN : 0 ≤ N := orbitPrimeBound_nonneg L X k
  have hu (p : Nat.Primes) : |((value p).val : ℝ) ^ k| ≤ M := by
    rw [abs_of_nonneg (by positivity)]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.le_of_lt_succ (value p).isLt
  have hv := orbitPrimeWeight_abs_le L X k
  have hout (p : Nat.Primes) (hp : (p : ℕ) ∉ S) :
      ((value p).val : ℝ) ^ k = orbitPrimeWeight L X k p := by
    unfold orbitPrimeWeight
    exact_mod_cast hcounts p hp
  obtain ⟨C, hC, hbound⟩ := orbitFieldPrimeSum_abelBound L X k
  refine ⟨C + S.card * (M + N), by positivity, ?_⟩
  filter_upwards [hbound, self_mem_nhdsWithin] with s hbs hs
  have hd := primeWeightedDirichletSum_finite_change
    (fun p => ((value p).val : ℝ) ^ k) (orbitPrimeWeight L X k) S
    hu hv (add_nonneg hM hN) hs hout
    (fun p _ => (abs_sub _ _).trans (add_le_add (hu p) (hv p)))
  rw [← primeCountMoment_eq_weighted, orbitPrimeWeight_dirichlet_eq L X k hs] at hd
  have ht := abs_sub_le (primeCountMoment value s k) (orbitFieldPrimeSum L X k s)
    ((tupleOrbitCount (L ≃ₐ[ℚ] L) X k : ℝ) * Real.log (1 / (s - 1)))
  linarith

/-- finitely exceptional actual orbit-field
identities give the precise harmonic law of every prime-count class.
-/
theorem primeCountClass_mertens_of_orbit_fields
    (value : Nat.Primes → CountValue (Fintype.card X))
    (hcounts : ∀ k : CountValue (Fintype.card X), ∃ S : Finset ℕ,
      ∀ p : Nat.Primes, (p : ℕ) ∉ S →
        letI : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k.val → X)) :=
          Fintype.ofFinite _
        (value p).val ^ k.val =
          ∑ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k.val → X),
            idealNormCount (tupleOrbitField L X k.val o) p) :
    ∀ f : CountValue (Fintype.card X),
      LambertDigits.Resonance.ZeroBlocks.ActiveMertens (primeCountClass value f)
        (fixedPointDistribution (L ≃ₐ[ℚ] L) X f) := by
  apply primeCountClass_mertens_of_orbit_moments (L ≃ₐ[ℚ] L) X value
  intro k
  obtain ⟨S, hS⟩ := hcounts k
  exact primeCountMoment_abelBound_of_orbit_fields L X value k.val S hS

#print axioms primeCountMoment_abelBound_of_orbit_fields
#print axioms primeCountClass_mertens_of_orbit_fields
end LambertDigits.NumberFields.Ideals
