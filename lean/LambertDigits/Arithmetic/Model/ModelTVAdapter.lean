import LambertDigits.Arithmetic.Model.ModelProductLaw
import LambertDigits.Arithmetic.Model.ModelMaximalCoupling

/-!
# Exact total variation form of the remaining model problem

For an actual nonempty sample, the required count vector coupling
is exactly equivalent to the total variation bound between its
finite arithmetic fiber distribution and the full independent
Poisson product. Normalization and maximal coupling are established;
the arithmetic estimate of this distance is not assumed in advance here.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

theorem vector_discrepancy_iff_ne {I : Type} (v z : I → ℕ) :
    (∃ i, v i ≠ z i) ↔ v ≠ z := by
  constructor
  · rintro ⟨i, hi⟩ heq
    exact hi (congrFun heq i)
  · intro hne
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, hi⟩

theorem vector_discrepancy_mass {I : Type}
    (C : DiscreteDistribution ((I → ℕ) × (I → ℕ))) :
    C.eventMass (fun vz => vz.1 ≠ vz.2) =
      ∑' vz, if (∃ i, vz.1 i ≠ vz.2 i) then C.mass vz else 0 := by
  unfold DiscreteDistribution.eventMass
  apply tsum_congr
  intro vz
  by_cases h : vz.1 = vz.2
  · simp [h]
  · have hex := (vector_discrepancy_iff_ne vz.1 vz.2).mpr h
    simp [h, hex]

namespace ModelImport

/-- The remaining distance is literally a sum of concrete real masses. -/
def countTV (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q) : ℝ :=
  (∑' v : Offset T → ℕ,
    |((countFiber N Q T P s v).card : ℝ) / (probe N Q s).card -
      ∏ t : Offset T, PaperParameter.poissonMass (mean P) (v t)|) / 2

theorem count_tv_eq (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) :
    countTV N Q T P s =
      (arithmeticCountLaw N Q T P s hS).totalvariation (poissonLaw T P) := by
  unfold countTV DiscreteDistribution.totalvariation
  congr 1
  apply tsum_congr
  intro v
  rw [arithmetic_count_law_mass, poisson_law_mass]

/-- For a nonempty sample, the model coupling contains exactly the stated
total variation approximation and no additional probabilistic assumption. -/
theorem count_coupling_iff_tv (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) :
    Nonempty (CountCoupling N xi Q T P s) ↔
      countTV N Q T P s ≤ 4 / xi ^ 4 := by
  let p := arithmeticCountLaw N Q T P s hS
  let q := poissonLaw T P
  rw [count_tv_eq N Q T P s hS]
  change Nonempty (CountCoupling N xi Q T P s) ↔ p.totalvariation q ≤ 4 / xi ^ 4
  constructor
  · rintro ⟨C⟩
    apply DiscreteDistribution.total_variation_le_of_boundary_sums p q C.law
    · intro v
      simpa only [p, arithmetic_count_law_mass] using C.arith_marginal v
    · intro z
      simpa only [q, poisson_law_mass] using C.poisson_marginal z
    · convert C.error using 1
      unfold DiscreteDistribution.eventMass
      apply tsum_congr
      intro vz
      by_cases heq : vz.1 = vz.2
      · simp [heq]
      · have hex := (vector_discrepancy_iff_ne vz.1 vz.2).mpr heq
        simp [heq, hex]
  · intro hTV
    obtain ⟨C, hlinks, hrechts, hfehler⟩ :=
      DiscreteDistribution.coupling_exists_of_total_variation_le p q hTV
    refine ⟨{
      law := C
      arith_marginal := ?_
      poisson_marginal := ?_
      error := ?_ }⟩
    · intro v
      rw [← DiscreteDistribution.image_fst_mass, hlinks]
      exact arithmetic_count_law_mass N Q T P s hS v
    · intro z
      rw [← DiscreteDistribution.image_snd_mass, hrechts]
      exact poisson_law_mass T P z
    · convert hfehler using 1
      unfold DiscreteDistribution.eventMass
      apply tsum_congr
      intro vz
      by_cases heq : vz.1 = vz.2
      · simp [heq]
      · have hex := (vector_discrepancy_iff_ne vz.1 vz.2).mpr heq
        simp [heq, hex]

#print axioms count_tv_eq
#print axioms count_coupling_iff_tv

end ModelImport
end LambertDigits.Arithmetic.Model
