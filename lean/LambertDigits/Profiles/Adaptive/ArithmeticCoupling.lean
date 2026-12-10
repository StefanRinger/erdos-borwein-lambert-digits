import LambertDigits.Sieve.Endpoints
import LambertDigits.Arithmetic.Model.ModelImportAdapter
import LambertDigits.Foundations.Entropy.FrameworkData

/-!
# The joint arithmetic and Poisson source

The source marginal and all dependent remainders are retained exactly
under the source lifting.
-/
noncomputable section
open Filter Real Finset
open scoped Topology BigOperators Classical
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:window (Lemma F.31), the full joint arithmetic and Poisson source.
-/
structure ArithmeticCoupling (N ξ : ℝ) (Q : ℕ) (T P : Finset ℕ) (a : Fin Q) where
  law : DiscreteDistribution (ℕ × (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ))
  source : ∀ n, (law.image Prod.fst).mass n = uniformMass (probe N Q a) n
  model : law.image Prod.snd = poissonLaw T P
  error : law.eventMass (fun nz => count T P nz.1 ≠ nz.2) ≤ 4 / ξ ^ 4

/-- Paper: lem:window (Lemma F.31), reuse of the proved uniform fibre lifting.
-/
def arithmeticCouplingOfCounters (N ξ : ℝ) (Q : ℕ) (T P : Finset ℕ) (a : Fin Q)
    (hS : (probe N Q a).Nonempty) (C : CountCoupling N ξ Q T P a) :
    ArithmeticCoupling N ξ Q T P a := by
  have hC : ∀ v : LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ, (∑' z, C.law.mass (v,z)) =
      (fiberCount (probe N Q a) (count T P) v : ℝ) / (probe N Q a).card := by
    intro v
    have hcard : (countFiber N Q T P a v).card =
        fiberCount (probe N Q a) (count T P) v := by
      unfold fiberCount
      congr 1
      ext n
      simp only [mem_count_fiber_iff, mem_filter]
    simpa only [hcard] using C.arith_marginal v
  let H := uniformFiberLift (probe N Q a) hS (count T P) C.law hC
  refine ⟨H.law, ?_, ?_, ?_⟩
  · intro n
    rw [DiscreteDistribution.image_fst_mass, H.firstMarginalDistribution]
    simp only [uniformMass, one_div]
  · apply DiscreteDistribution.ext_mass
    intro z
    rw [DiscreteDistribution.image_snd_mass, H.second_marginal_distribution,
      C.poisson_marginal, poisson_law_mass]
  · apply H.discrepancy_le
    convert C.error using 1
    unfold DiscreteDistribution.eventMass
    apply tsum_congr
    intro vz
    by_cases he : vz.1 = vz.2
    · simp [he]
    · have hx : ∃ t : LambertDigits.Arithmetic.Model.ModelImport.Offset T, vz.1 t ≠ vz.2 t := by
        simpa only [funext_iff, not_forall] using he
      simp [he, hx]

/-- Paper: lem:window (Lemma F.31), exact support of the arithmetic marginal.
-/
theorem ArithmeticCoupling.zeroOutsideSource {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a) {n : ℕ}
    (hn : n ∉ probe N Q a) (z : LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) :
    C.law.mass (n,z) = 0 := by
  have hle := (C.law.sum.summable.prod_factor n).le_tsum z
    (fun z' _ => C.law.nonneg (n,z'))
  rw [← DiscreteDistribution.image_fst_mass, C.source, uniformMass, if_neg hn] at hle
  exact le_antisymm hle (C.law.nonneg _)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.arithmeticCouplingOfCounters
#print axioms LambertDigits.Profiles.Adaptive.ArithmeticCoupling.zeroOutsideSource
