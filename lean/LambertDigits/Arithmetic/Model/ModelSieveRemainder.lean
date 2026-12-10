import LambertDigits.Arithmetic.Model.ModelResidueClassesConnection
import LambertDigits.Arithmetic.Model.ModelTVAdapter

/-! # The exact arithmetic distance remaining in Lemma

After the established Poisson comparison, the total variation between
the actual interval sample and the independent residue class model
remains. The following theorem is an inequality between completely
defined laws, not an additional model assumption. The empty shift
case is fully settled without a sieve argument.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

namespace DiscreteDistribution

/-- On a state type with at most one element, all normalized laws agree.
Existence of a law already supplies the required normalization;
a separately nonempty support is unnecessary. -/
theorem eq_of_subsingleton {A : Type} [Subsingleton A]
    (p q : DiscreteDistribution A) : p = q := by
  apply ext_mass
  intro a
  have hp : (∑' b, p.mass b) = p.mass a := by
    apply tsum_eq_single a
    intro b hb
    exact (hb (Subsingleton.elim b a)).elim
  have hq : (∑' b, q.mass b) = q.mass a := by
    apply tsum_eq_single a
    intro b hb
    exact (hb (Subsingleton.elim b a)).elim
  rw [p.sum.tsum_eq] at hp
  rw [q.sum.tsum_eq] at hq
  exact hp.symm.trans hq

theorem totalvariation_eq_zero_of_subsingleton {A : Type} [Subsingleton A]
    (p q : DiscreteDistribution A) : p.totalvariation q = 0 := by
  rw [eq_of_subsingleton p q]
  simp [totalvariation]

end DiscreteDistribution

namespace ModelImport

/-- The arithmetic sieve remainder is a distance between concrete normalized laws. -/
def residueClassesDistance (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) (hpos : ∀ p : ↥P, 0 < p.val) : ℝ :=
  (arithmeticCountLaw N Q T P s hS).totalvariation
    (residueClassesReferenceLaw T P hpos)

/-- The full count vector distance costs the arithmetic sieve remainder
plus exactly the prime Poisson error already established. -/
theorem count_tv_le_residue_classes_distance (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty)
    (hxi : 2 ≤ xi) (hT : (T.card : ℝ) ≤ xi ^ 3)
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12)
    (hP : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ)) :
    countTV N Q T P s ≤
      residueClassesDistance N Q T P s hS (fun p => (hP p.val p.property).1.pos) +
        2 * xi ^ 6 / (xi ^ 12 - 1) := by
  rw [count_tv_eq N Q T P s hS]
  exact (DiscreteDistribution.total_variation_triangle _
    (residueClassesReferenceLaw T P (fun p => (hP p.val p.property).1.pos)) _).trans
      (add_le_add le_rfl (residue_classes_reference_poisson_total_variation T P hxi hT hdiam hP))

/-- The empty shift case of Lemma is exact for every prime window.
-/
theorem count_tv_empty_shift_set (N : ℝ) (Q : ℕ) (P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) :
    countTV N Q ∅ P s = 0 := by
  rw [count_tv_eq N Q ∅ P s hS]
  exact DiscreteDistribution.totalvariation_eq_zero_of_subsingleton _ _

theorem count_coupling_empty_shift_set (N xi : ℝ) (Q : ℕ) (P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) :
    Nonempty (CountCoupling N xi Q ∅ P s) := by
  apply (count_coupling_iff_tv N xi Q ∅ P s hS).mpr
  rw [count_tv_empty_shift_set N Q P s hS]
  positivity

#print axioms count_tv_le_residue_classes_distance
#print axioms count_coupling_empty_shift_set

end ModelImport
end LambertDigits.Arithmetic.Model
