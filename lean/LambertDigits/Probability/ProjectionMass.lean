import LambertDigits.Probability.ProjectionData
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Measure-theoretic target-list projection

The countable input is not truncated. The image of the entire reference
product is exactly the product of the image references. KL here is
Mathlib's measure-theoretic extended nonnegative `klDiv`; neither failed
absolute continuity nor infinite entropy disappears through a real zero
convention. The bridge to the finite real core is stated separately.
-/

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace LambertDigits.Probability

/-- Coordinatewise projection of the product reference for measurable
alphabets. In particular, countable alphabets with measurable points are included. -/
theorem projection_product_mass {ι : Type*} [Fintype ι]
    {E B : ι → Type*} [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (B i)]
    (q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (q i)]
    (A : ∀ i, E i → B i) (hA : ∀ i, Measurable (A i)) :
    (Measure.pi q).map (fun x i => A i (x i)) =
      Measure.pi (fun i => (q i).map (A i)) := by
  letI (i : ι) : IsProbabilityMeasure ((q i).map (A i)) :=
    (Measure.isProbabilityMeasure_map_iff (hA i).aemeasurable).mpr inferInstance
  exact Measure.pi_map_pi (fun i => (hA i).aemeasurable)

/-- S-P, the KL part with the exact product of site-image references. -/
theorem projection_kl_div_le {ι : Type*} [Fintype ι]
    {E B : ι → Type*} [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (B i)]
    (P : Measure (∀ i, E i)) [IsProbabilityMeasure P]
    (q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (q i)]
    (A : ∀ i, E i → B i) (hA : ∀ i, Measurable (A i)) :
    InformationTheory.klDiv (P.map (fun x i => A i (x i)))
        (Measure.pi (fun i => (q i).map (A i))) ≤
      InformationTheory.klDiv P (Measure.pi q) := by
  rw [← projection_product_mass q A hA]
  exact InformationTheory.klDiv_map_le _ _
    (Measurable.of_eval fun i => (hA i).comp (measurable_pi_apply i))

/-- Reference hit mass as an exact measure identity, without truncating the input. -/
theorem projection_mass_hit_mass {E : Type*} [MeasurableSpace E] {J : ℕ}
    [MeasurableSpace (targetList J)] [MeasurableSingletonClass (targetList J)]
    (q : Measure E) (A : E → targetList J) (hA : Measurable A) (a : Fin J) :
    (q.map A) {B | a ∈ B} = q {z | a ∈ A z} := by
  exact Measure.map_apply hA ((Set.toFinite {B : targetList J | a ∈ B}).measurableSet)

/-- Every measurable statistic of the projected field retains exactly its law. -/
theorem projection_mass_statistics {E B C : Type*}
    [MeasurableSpace E] [MeasurableSpace B] [MeasurableSpace C]
    (P : Measure E) (A : E → B) (hA : Measurable A)
    (T : B → C) (hT : Measurable T) :
    (P.map A).map T = P.map (fun x => T (A x)) :=
  Measure.map_map hT hA

/-- On countable site alphabets, no additional measurability assumption
on the target maps fixed in advance is needed. -/
theorem projection_kl_div_countable {ι : Type*} [Fintype ι]
    {E B : ι → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, Countable (E i)]
    [∀ i, MeasurableSingletonClass (E i)] [∀ i, MeasurableSpace (B i)]
    (P : Measure (∀ i, E i)) [IsProbabilityMeasure P]
    (q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (q i)]
    (A : ∀ i, E i → B i) :
    InformationTheory.klDiv (P.map (fun x i => A i (x i)))
        (Measure.pi (fun i => (q i).map (A i))) ≤
      InformationTheory.klDiv P (Measure.pi q) :=
  projection_kl_div_le P q A (fun i => measurable_of_countable (A i))

#print axioms projection_product_mass
#print axioms projection_kl_div_le
#print axioms projection_mass_hit_mass
#print axioms projection_kl_div_countable

end LambertDigits.Probability
