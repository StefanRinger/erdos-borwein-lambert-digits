import LambertDigits.Arithmetic.Model.ModelSieveRemainder
import LambertDigits.Arithmetic.Model.ModelLargeAtomsRates

/-! # The actual prime atoms before count projection

The arithmetic sample and independent reference model are described
on the same full prime indicator space. Counts are exact pushforwards
of these laws.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelImport
open DiscreteDistribution ModelOnePrime ModelWindow

set_option backward.isDefEq.respectTransparency false

def primePatterns (T P : Finset ℕ) (n : ℕ) : ↥P → Offset T → ℕ :=
  fun p t => if p.val ∣ n + t.val then 1 else 0

def patternsSum (T P : Finset ℕ) (v : ↥P → Offset T → ℕ) : Offset T → ℕ :=
  fun t => ∑ p : ↥P, v p t

theorem patterns_sum_arithmetic (T P : Finset ℕ) (n : ℕ) :
    patternsSum T P (primePatterns T P n) = count T P n := by
  funext t
  change (∑ p : ↥P, if p.val ∣ n + t.val then 1 else 0) =
    (P.filter fun p => p ∣ n + t.val).card
  calc
    _ = ∑ p ∈ P, if p ∣ n + t.val then 1 else 0 :=
      Finset.sum_coe_sort P (fun p : ℕ => if p ∣ n + t.val then 1 else 0)
    _ = _ := by rw [← sum_filter]; simp

def arithmeticPrimePatternsLaw (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) : DiscreteDistribution (↥P → Offset T → ℕ) :=
  (uniformFinsetLaw (probe N Q s) hS).image (primePatterns T P)

def referencePrimePatternsLaw (T P : Finset ℕ) (hpos : ∀ p : ↥P, 0 < p.val) :
    DiscreteDistribution (↥P → Offset T → ℕ) :=
  productLaw (fun p : ↥P =>
    (uniformResidueClass p.val (hpos p)).image
      (residueClassesIndicator (fun t : Offset T => site p.val (hpos p) t.val)))

theorem arithmetic_prime_patterns_image_count (N : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) :
    (arithmeticPrimePatternsLaw N Q T P s hS).image (patternsSum T P) =
      arithmeticCountLaw N Q T P s hS := by
  unfold arithmeticPrimePatternsLaw arithmeticCountLaw
  rw [image_composition]
  congr 1
  funext n
  exact patterns_sum_arithmetic T P n

theorem reference_prime_patterns_image_count (T P : Finset ℕ)
    (hpos : ∀ p : ↥P, 0 < p.val) :
    (referencePrimePatternsLaw T P hpos).image (patternsSum T P) =
      residueClassesReferenceLaw T P hpos := rfl

/-- The same exact finite fiber ratio as for the arithmetic count. -/
theorem arithmetic_prime_patterns_mass (N : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) (v : ↥P → Offset T → ℕ) :
    (arithmeticPrimePatternsLaw N Q T P s hS).mass v =
      (((probe N Q s).filter fun n => primePatterns T P n = v).card : ℝ) /
        (probe N Q s).card := by
  unfold arithmeticPrimePatternsLaw
  rw [uniform_finset_law_image_mass]
  congr 2
  apply congrArg Finset.card
  ext n
  simp only [mem_filter]

/-- The count comparison is at most the comparison of the finer prime atoms. -/
theorem residue_classes_distance_le_prime_patterns_tv (N : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) (hpos : ∀ p : ↥P, 0 < p.val) :
    residueClassesDistance N Q T P s hS hpos ≤
      (arithmeticPrimePatternsLaw N Q T P s hS).totalvariation
        (referencePrimePatternsLaw T P hpos) := by
  unfold residueClassesDistance
  rw [← arithmetic_prime_patterns_image_count N Q T P s hS,
    ← reference_prime_patterns_image_count T P hpos]
  exact total_variation_image_le _ _ _

/-- The actual prime reference rows have exactly the categorical law
whose large-atom moment has already been computed. -/
theorem reference_prime_patterns_eq_categorical (T P : Finset ℕ)
    (hpos : ∀ p : ↥P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) :
    referencePrimePatternsLaw T P hpos =
      ModelLargeAtoms.referenceLaw (I := Offset T) (fun p : ↥P => (p.val : ℝ))
        (fun p => by exact_mod_cast hpos p)
        (fun p => residue_classes_intensity_le_one (hpos p)
          (fun t : Offset T => site p.val (hpos p) t.val)
          (site_offset_injective T p.val (hpos p) (hdiam p.val p.property))) := by
  unfold referencePrimePatternsLaw ModelLargeAtoms.referenceLaw
  congr 1
  funext p
  exact uniform_residue_class_indicator_image (hpos p)
    (fun t : Offset T => site p.val (hpos p) t.val)
    (site_offset_injective T p.val (hpos p) (hdiam p.val p.property))

/-- The exact small-atom discrepancy still to be controlled; its cutoff
uses the same core as the established reference large-atom rate. -/
def smallAtomDeviation (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) (hpos : ∀ p : ↥P, 0 < p.val) : ℝ :=
  (arithmeticPrimePatternsLaw N Q T P s hS).partialDeviation
    (referencePrimePatternsLaw T P hpos)
    (fun v => ModelLargeAtoms.core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ))

#print axioms arithmetic_prime_patterns_image_count
#print axioms residue_classes_distance_le_prime_patterns_tv
#print axioms reference_prime_patterns_eq_categorical

end LambertDigits.Arithmetic.Model.ModelImport
