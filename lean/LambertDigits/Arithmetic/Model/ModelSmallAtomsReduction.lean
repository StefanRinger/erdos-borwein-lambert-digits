import LambertDigits.Arithmetic.Model.ModelAtomLaws

/-!
# Reducing the whole model to the small arithmetic atoms

The remaining quantity is the sum of
absolute atom mass differences on Core≤N^(1/2). Every other part
of the comparison, including large reference atoms and the whole
Poisson vector, is paid for in this module using established theorems.
The small-atom bound itself is a separate premise here.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelImport
open DiscreteDistribution ModelOnePrime

set_option backward.isDefEq.respectTransparency false

/-- The remaining quantity is a concrete series of finite fiber ratios. -/
theorem small_atom_deviation_mass (N : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) (hpos : ∀ p : ↥P, 0 < p.val) :
    smallAtomDeviation N Q T P s hS hpos =
      ∑' v : ↥P → Offset T → ℕ,
        if ModelLargeAtoms.core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ) then
          |(((probe N Q s).filter fun n => primePatterns T P n = v).card : ℝ) /
            (probe N Q s).card - (referencePrimePatternsLaw T P hpos).mass v|
        else 0 := by
  unfold smallAtomDeviation partialDeviation
  apply tsum_congr
  intro v
  rw [arithmetic_prime_patterns_mass]

/-- After separating small and large atoms, only the small arithmetic
discrepancy remains. The remainder exp(−xi³) is already established. -/
theorem residue_classes_distance_le_small_atoms (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty)
    (hN : 1 < N) (hxi : 15 ≤ xi) (hT : (T.card : ℝ) ≤ xi ^ 3)
    (hWindowRange : modelPrimeWeightThreshold ≤ modelWindowEnd N xi)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ modelWindowEnd N xi)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) :
    residueClassesDistance N Q T P s hS (fun p => (hP p.val p.property).1.pos) ≤
      smallAtomDeviation N Q T P s hS (fun p => (hP p.val p.property).1.pos) +
        Real.exp (-(xi ^ 3)) := by
  let hpos : ∀ p : ↥P, 0 < p.val := fun p => (hP p.val p.property).1.pos
  let G : (↥P → Offset T → ℕ) → Prop :=
    fun v => ModelLargeAtoms.core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ)
  let hNorm : ∀ p : ↥P, (Fintype.card (Offset T) : ℝ) / (p.val : ℝ) ≤ 1 :=
    fun p => residue_classes_intensity_le_one (hpos p)
      (fun t : Offset T => site p.val (hpos p) t.val)
      (site_offset_injective T p.val (hpos p) (hdiam p.val p.property))
  have hTail : (referencePrimePatternsLaw T P hpos).eventMass (fun v => ¬G v) ≤
      Real.exp (-(xi ^ 3)) := by
    rw [reference_prime_patterns_eq_categorical T P hpos hdiam]
    have hh := ModelLargeAtoms.reference_large_atoms_paper (I := Offset T) P hN hxi
      (by simpa only [Fintype.card_coe] using hT) hWindowRange hP hNorm
    simpa only [G, not_le] using hh
  apply (residue_classes_distance_le_prime_patterns_tv N Q T P s hS hpos).trans
  exact (total_variation_le_small_atoms
    (arithmeticPrimePatternsLaw N Q T P s hS) (referencePrimePatternsLaw T P hpos) G).trans
      (add_le_add le_rfl hTail)

/-- The whole model total variation is a concrete small-atom discrepancy
plus two fully established errors. In particular, no arithmetic large-atom
moment is added as a hidden hypothesis. -/
theorem count_tv_le_small_atom_deviation (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty)
    (hN : 1 < N) (hxi : 15 ≤ xi) (hT : (T.card : ℝ) ≤ xi ^ 3)
    (hWindowRange : modelPrimeWeightThreshold ≤ modelWindowEnd N xi)
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12)
    (hP : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧ (p : ℝ) ≤ modelWindowEnd N xi) :
    countTV N Q T P s ≤
      smallAtomDeviation N Q T P s hS (fun p => (hP p.val p.property).1.pos) +
        Real.exp (-(xi ^ 3)) + 2 * xi ^ 6 / (xi ^ 12 - 1) := by
  have hRest := residue_classes_distance_le_small_atoms N xi Q T P s hS hN hxi hT hWindowRange
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩)
    (fun p hp t ht u hu => (hdiam t ht u hu).trans (hP p hp).2.1)
  exact (count_tv_le_residue_classes_distance N xi Q T P s hS (by linarith) hT hdiam
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)).trans (add_le_add hRest le_rfl)

#print axioms small_atom_deviation_mass
#print axioms residue_classes_distance_le_small_atoms
#print axioms count_tv_le_small_atom_deviation

end LambertDigits.Arithmetic.Model.ModelImport
