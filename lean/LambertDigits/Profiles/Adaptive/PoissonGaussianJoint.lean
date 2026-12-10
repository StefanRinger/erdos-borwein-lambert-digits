import LambertDigits.Profiles.Adaptive.PoissonGaussianCharacteristic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.ProductMeasure

/-! # The complete finite-dimensional Poisson Gaussian limit

This is the actual full product law at each real intensity; no assertion
of independence about the later arithmetic remainder is introduced.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology NNReal
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:poissonmass (Lemma A.7), prop:bounded (Proposition F.33), Step 2.
The actual image law of a single normalized Poisson variable.
-/
def normalizedPoissonLaw (u : ℝ≥0) : Measure ℝ :=
  (poissonMeasure u).map (fun n : ℕ => ((n : ℝ) - u) / Real.sqrt u)

/-- Paper: lem:poissonmass (Lemma A.7), prop:bounded (Proposition F.33), Step 2.
-/
instance normalizedPoissonLawProbability (u : ℝ≥0) :
    IsProbabilityMeasure (normalizedPoissonLaw u) := by
  unfold normalizedPoissonLaw
  exact (Measure.isProbabilityMeasure_map_iff
    Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Paper: lem:poissonmass (Lemma A.7), prop:bounded (Proposition F.33), Step 2.
An exact finite-product adapter before taking any limit.
-/
theorem normalizedPoissonProductMeasure (r : ℕ) (u : ℝ≥0) :
    (Measure.pi (fun _ : Fin r => poissonMeasure u)).map
      (fun z : Fin r → ℕ => WithLp.toLp 2
        (fun j => ((z j : ℝ) - u) / Real.sqrt u)) =
    (Measure.pi (fun _ : Fin r => normalizedPoissonLaw u)).map
      (WithLp.toLp 2) := by
  have hmap := Measure.pi_map_pi
    (μ := fun _ : Fin r => poissonMeasure u)
    (f := fun _ : Fin r => fun n : ℕ => ((n : ℝ) - u) / Real.sqrt u)
    (fun _ => Measurable.of_discrete.aemeasurable)
  change _ = (Measure.pi (fun _ : Fin r =>
    (poissonMeasure u).map (fun n : ℕ => ((n : ℝ) - u) / Real.sqrt u))).map
      (WithLp.toLp 2)
  rw [← hmap, Measure.map_map (WithLp.measurable_toLp 2 (Fin r → ℝ))
    (by fun_prop)]
  rfl

/-- Paper: lem:poissonmass (Lemma A.7), prop:bounded (Proposition F.33), Step 2.
The joint Gaussian limit, first in Euclidean space.
-/
theorem poissonGaussianEuclidean (r : ℕ) (u : ℕ → ℝ≥0)
    (hu : Tendsto (fun i => (u i : ℝ)) atTop atTop) :
    TendstoInDistribution
      (fun i (z : Fin r → ℕ) => WithLp.toLp 2
        (fun j => ((z j : ℝ) - u i) / Real.sqrt (u i)))
      atTop (WithLp.toLp 2 : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r))
      (fun i => Measure.pi (fun _ : Fin r => poissonMeasure (u i)))
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)) := by
  refine ⟨fun _ => (by fun_prop : Measurable _).aemeasurable,
    (WithLp.measurable_toLp 2 (Fin r → ℝ)).aemeasurable, ?_⟩
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto
    (fun i => charFun ((Measure.pi (fun _ : Fin r => poissonMeasure (u i))).map
      (fun z : Fin r → ℕ => WithLp.toLp 2
        (fun j => ((z j : ℝ) - u i) / Real.sqrt (u i)))) t)
    atTop (𝓝 (charFun
      ((Measure.pi (fun _ : Fin r => gaussianReal 0 1)).map (WithLp.toLp 2)) t))
  simp_rw [normalizedPoissonProductMeasure, charFun_pi]
  exact tendsto_finsetProd Finset.univ (fun j _ =>
    normalizedPoissonCharFunTendsto u hu (t j))

/-- Paper: lem:poissonmass (Lemma A.7), prop:bounded (Proposition F.33), Step 2.
The fixed `Fin r`-dimensional vector converges jointly to independent
standard Gaussian coordinates. The intensities are real and may differ
at every scale.
-/
theorem poissonGaussianJoint (r : ℕ) (u : ℕ → ℝ≥0)
    (hu : Tendsto (fun i => (u i : ℝ)) atTop atTop) :
    TendstoInDistribution
      (fun i (z : Fin r → ℕ) j => ((z j : ℝ) - u i) / Real.sqrt (u i))
      atTop (id : (Fin r → ℝ) → (Fin r → ℝ))
      (fun i => Measure.pi (fun _ : Fin r => poissonMeasure (u i)))
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)) := by
  have h := (poissonGaussianEuclidean r u hu).continuous_comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin r => ℝ))
  convert! h using 1 <;> rfl

/-- Paper: lem:poissonmass (Lemma A.7), prop:bounded (Proposition F.33), Step 2.
A fixed common real shift is applied only after the joint limit.
-/
theorem shiftedPoissonGaussianJoint (r : ℕ) (u : ℕ → ℝ≥0)
    (hu : Tendsto (fun i => (u i : ℝ)) atTop atTop) (t : ℝ) :
    TendstoInDistribution
      (fun i (z : Fin r → ℕ) j => t + ((z j : ℝ) - u i) / Real.sqrt (u i))
      atTop (fun z : Fin r → ℝ => fun j => t + z j)
      (fun i => Measure.pi (fun _ : Fin r => poissonMeasure (u i)))
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)) := by
  have h := (poissonGaussianJoint r u hu).continuous_comp
    (show Continuous (fun z : Fin r → ℝ => fun j => t + z j) by fun_prop)
  simpa only [Function.comp_def, id_eq] using h

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.normalizedPoissonLawProbability
#print axioms LambertDigits.Profiles.Adaptive.normalizedPoissonProductMeasure
#print axioms LambertDigits.Profiles.Adaptive.poissonGaussianEuclidean
#print axioms LambertDigits.Profiles.Adaptive.poissonGaussianJoint
#print axioms LambertDigits.Profiles.Adaptive.shiftedPoissonGaussianJoint
