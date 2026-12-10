import LambertDigits.Arithmetic.Model.ModelProductCoupling
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Poisson.Basic

/-! # Measures of the discrete laws

Every mass, event, pushforward and full product is preserved;
no independence is imposed on the arithmetic remainder.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical Topology BigOperators NNReal

namespace LambertDigits.Profiles.Adaptive.DiscreteLaw

set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact conversion of the actual discrete law.
-/
def toMeasure {A : Type} [MeasurableSpace A] (p : DiscreteDistribution A) : Measure A :=
  Measure.sum (fun a => ENNReal.ofReal (p.mass a) • Measure.dirac a)

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact conversion of the actual discrete law.
-/
instance toMeasureProbability {A : Type} [MeasurableSpace A]
    (p : DiscreteDistribution A) : IsProbabilityMeasure (toMeasure p) :=
  p.sum.isProbabilityMeasure_sum_dirac p.nonneg

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact conversion of the actual discrete law.
-/
@[simp] theorem toMeasureSingleton {A : Type} [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A) (a : A) :
    (toMeasure p) {a} = ENNReal.ofReal (p.mass a) := by
  exact Measure.sum_smul_dirac_singleton

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact conversion of the actual discrete law.
-/
@[simp] theorem toMeasureRealSingleton {A : Type} [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A) (a : A) :
    (toMeasure p).real {a} = p.mass a := by
  rw [measureReal_def, toMeasureSingleton, ENNReal.toReal_ofReal (p.nonneg a)]

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact conversion of the actual discrete law.
-/
theorem toMeasureApply {A : Type} [MeasurableSpace A]
    (p : DiscreteDistribution A) (E : Set A) (hE : MeasurableSet E) :
    (toMeasure p) E = ENNReal.ofReal (∑' a, if a ∈ E then p.mass a else 0) := by
  have hs : Summable (fun a => if a ∈ E then p.mass a else 0) := by
    convert p.sum.summable.indicator E using 1 <;> rfl
  have hn : ∀ a, 0 ≤ (if a ∈ E then p.mass a else 0) := by
    intro a
    split_ifs
    · exact p.nonneg a
    · exact le_rfl
  rw [toMeasure, Measure.sum_apply _ hE, ENNReal.ofReal_tsum_of_nonneg hn hs]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ E <;> simp [Measure.smul_apply, Measure.dirac_apply, hE, ha]

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact conversion of the actual discrete law.
-/
theorem toMeasureRealApply {A : Type} [MeasurableSpace A]
    (p : DiscreteDistribution A) (E : Set A) (hE : MeasurableSet E) :
    (toMeasure p).real E = ∑' a, if a ∈ E then p.mass a else 0 := by
  rw [measureReal_def, toMeasureApply p E hE, ENNReal.toReal_ofReal]
  apply tsum_nonneg
  intro a
  split_ifs
  · exact p.nonneg a
  · exact le_rfl

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact conversion of the actual discrete law.
-/
theorem toMeasureRealEvent {A : Type} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A) (E : A → Prop) :
    (toMeasure p).real {a | E a} = p.eventMass E := by
  exact toMeasureRealApply p {a | E a} (Set.to_countable _).measurableSet

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact conversion of the actual discrete law.
-/
theorem toMeasureMap {A B : Type} [Countable A] [Countable B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (p : DiscreteDistribution A) (f : A → B) :
    toMeasure (p.image f) = (toMeasure p).map f := by
  apply Measure.ext_of_singleton
  intro b
  rw [toMeasureSingleton, Measure.map_apply (measurable_of_countable f)
    (measurableSet_singleton b), toMeasureApply p _
      ((measurable_of_countable f) (measurableSet_singleton b))]
  congr 1

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact conversion of the actual discrete law.
-/
theorem integralToMeasure {A : Type} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : A → E) :
    ∫ a, f a ∂(toMeasure p) = ∑' a, p.mass a • f a := by
  rw [toMeasure, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro a
  rw [ENNReal.toReal_ofReal (p.nonneg a)]

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact conversion of the actual discrete law.
-/
theorem toMeasureProduct {I A : Type} [Fintype I] [Countable A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : I → DiscreteDistribution A) :
    toMeasure (productLaw p) = Measure.pi (fun i => toMeasure (p i)) := by
  apply Measure.ext_of_singleton
  intro z
  rw [toMeasureSingleton, product_law_mass, Measure.pi_singleton]
  simp_rw [toMeasureSingleton]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => (p i).nonneg (z i))

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact conversion of the actual discrete law.
-/
theorem toMeasureNatProduct {I : Type} [Fintype I]
    (p : I → DiscreteDistribution ℕ) :
    toMeasure (finiteProduct p) = Measure.pi (fun i => toMeasure (p i)) := by
  rw [← product_law_nat_eq]
  exact toMeasureProduct p

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The original real Poisson masses are exactly Mathlib's Poisson measure.
-/
theorem poissonDistributionToMeasure (u : ℝ) (hu : 0 ≤ u) :
    toMeasure (poissonDistribution u hu) = poissonMeasure ⟨u, hu⟩ := by
  rfl

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The entire finite model vector has the literal full Poisson product measure.
-/
theorem windowPoissonToMeasure (T P : Finset ℕ) :
    toMeasure (poissonLaw T P) =
      Measure.pi (fun _ : Offset T => poissonMeasure ⟨mean P, mean_nonneg P⟩) := by
  rw [poissonLaw, toMeasureNatProduct]
  simp_rw [poissonDistributionToMeasure]

end LambertDigits.Profiles.Adaptive.DiscreteLaw

#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.toMeasureProbability
#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.toMeasureRealSingleton
#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.toMeasureSingleton
#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.toMeasureRealApply
#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.toMeasureRealEvent
#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.toMeasureApply
#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.toMeasureMap
#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.integralToMeasure
#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.toMeasureProduct
#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.toMeasureNatProduct
#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.poissonDistributionToMeasure
#print axioms LambertDigits.Profiles.Adaptive.DiscreteLaw.windowPoissonToMeasure
