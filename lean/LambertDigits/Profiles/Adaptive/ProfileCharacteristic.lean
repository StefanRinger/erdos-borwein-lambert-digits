import LambertDigits.Profiles.Adaptive.ChangingProfilesWeak
import LambertDigits.Profiles.Adaptive.GaussianProduct
import LambertDigits.Profiles.Adaptive.PoissonGaussianJoint
import Mathlib.MeasureTheory.Integral.Pi

/-! # The finite profile characteristic limit with its actual Gaussian product

The complete original joint law enters weak convergence. The product
factorization is applied only to the proved Gaussian limiting law.
-/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Complex
open scoped Classical Topology ENNReal BigOperators BoundedContinuousFunction
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Steps 2 and 4.
-/
def shiftedGaussianVectorLaw (r : ℕ) (t : ℝ) : ProbabilityMeasure (Fin r → ℝ) :=
  ⟨(Measure.pi (fun _ : Fin r => gaussianReal 0 1)).map
      (fun x : Fin r → ℝ => fun j => t + x j),
    (Measure.isProbabilityMeasure_map_iff
      (show Measurable (fun x : Fin r → ℝ => fun j => t + x j) from
        Measurable.of_eval (fun j => measurable_const.add (measurable_pi_apply j))).aemeasurable).mpr
      inferInstance⟩

/-- Paper: prop:bounded (Proposition F.33), Steps 2 and 4.
-/
theorem shiftedGaussianVectorLawEqPi (r : ℕ) (t : ℝ) :
    (shiftedGaussianVectorLaw r t : Measure (Fin r → ℝ)) =
      Measure.pi (fun _ : Fin r => gaussianReal t 1) := by
  change (Measure.pi (fun _ : Fin r => gaussianReal 0 1)).map
    (fun x : Fin r → ℝ => fun j => t + x j) = _
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin r => gaussianReal 0 1)
    (f := fun _ : Fin r => fun x : ℝ => t + x)
    (fun _ => (measurable_const.add measurable_id).aemeasurable)
  simpa only [gaussianReal_map_const_add, zero_add] using hmap

/-- Paper: prop:bounded (Proposition F.33), Steps 2 and 4.
-/
theorem shiftedGaussianVectorMarginal (r : ℕ) (t : ℝ) (j : Fin r) :
    Measure.map (fun x : Fin r → ℝ => x j) (shiftedGaussianVectorLaw r t : Measure _) =
      gaussianReal t 1 := by
  rw [shiftedGaussianVectorLawEqPi]
  exact (measurePreserving_eval (fun _ : Fin r => gaussianReal t 1) j).map_eq

/-- Paper: prop:bounded (Proposition F.33), Steps 2 and 4.
-/
theorem shiftedGaussianVectorAtomless (r : ℕ) (t : ℝ) (j : Fin r) :
    NullSingletonClass (Measure.map (fun x : Fin r → ℝ => x j)
      (shiftedGaussianVectorLaw r t : Measure _)) := by
  rw [shiftedGaussianVectorMarginal]
  exact nullSingletonClass_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)

/-- Paper: prop:bounded (Proposition F.33), Steps 2 and 4.
-/
def profileCharacter {r : ℕ} (θ : Fin r → ℝ) : (Fin r → ℤ) →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨(fun z : Fin r → ℤ => ∏ j : Fin r, integerPhase (θ j) (z j)),
      continuous_of_discreteTopology⟩ 2 (by
        intro x y
        calc
          dist (∏ j : Fin r, integerPhase (θ j) (x j))
              (∏ j : Fin r, integerPhase (θ j) (y j))
              ≤ ‖∏ j : Fin r, integerPhase (θ j) (x j)‖ +
                ‖∏ j : Fin r, integerPhase (θ j) (y j)‖ := dist_le_norm_add_norm _ _
          _ ≤ 2 := by simp only [norm_prod, integerPhaseNorm, Finset.prod_const_one]; norm_num)

/-- Paper: prop:bounded (Proposition F.33), Steps 2 and 4.
-/
theorem profileCharacterApply {r : ℕ} (θ : Fin r → ℝ) (z : Fin r → ℤ) :
    profileCharacter θ z = ∏ j : Fin r, integerPhase (θ j) (z j) := rfl

/-- Paper: prop:bounded (Proposition F.33), Steps 2 and 4.
-/
theorem profileCharacterGaussianIntegral {r : ℕ} {g : ℝ → ℤ} (hg : Monotone g)
    (θ : Fin r → ℝ) (t : ℝ) :
    ∫ z : Fin r → ℤ, profileCharacter θ z ∂
      ((shiftedGaussianVectorLaw r t).map (fun x : Fin r → ℝ => fun j => g (x j))
        : Measure (Fin r → ℤ)) =
      ∏ j : Fin r, gaussianFactor g (θ j) t := by
  have hvec : Measurable (fun x : Fin r → ℝ => fun j => g (x j)) :=
    Measurable.of_eval fun j => hg.measurable.comp (measurable_pi_apply j)
  have hc := (profileCharacter θ).continuous.measurable
  change (∫ z : Fin r → ℤ, profileCharacter θ z ∂
    Measure.map (fun x : Fin r → ℝ => fun j => g (x j))
      ((Measure.pi (fun _ : Fin r => gaussianReal 0 1)).map
        (fun x : Fin r → ℝ => fun j => t + x j))) = _
  rw [integral_map hvec.aemeasurable hc.aestronglyMeasurable]
  have hshift : Measurable (fun x : Fin r → ℝ => fun j => t + x j) :=
    Measurable.of_eval fun j => measurable_const.add (measurable_pi_apply j)
  have hcomp : Measurable (fun x : Fin r → ℝ =>
      profileCharacter θ (fun j => g (x j))) := by
    simpa only [Function.comp_def] using hc.comp hvec
  rw [integral_map hshift.aemeasurable hcomp.aestronglyMeasurable]
  change (∫ x : Fin r → ℝ, ∏ j : Fin r, integerPhase (θ j) (g (t + x j))
    ∂Measure.pi (fun _ : Fin r => gaussianReal 0 1)) = _
  exact integral_fintype_prod_eq_prod (fun j (x : ℝ) => integerPhase (θ j) (g (t+x)))

/-- Paper: prop:bounded (Proposition F.33), Steps 2 and 4.
-/
theorem changingProfilesCharacteristicLimit {r : ℕ}
    {F : ℕ → ℝ → ℤ} {σ : ℕ → ℕ} {g : ℝ → ℤ}
    (hF : ∀ i, Measurable (F i)) (hg : Monotone g)
    (hstab : StabilizesOnConstantIntervals F σ g)
    (P : ℕ → Measure ℕ) [∀ i, IsProbabilityMeasure (P i)]
    (X : ℕ → ℕ → (Fin r → ℝ)) (t : ℝ)
    (hX : TendstoInDistribution X atTop (fun z : Fin r → ℝ => fun j => t + z j)
      P (Measure.pi (fun _ : Fin r => gaussianReal 0 1))) (θ : Fin r → ℝ) :
    Tendsto (fun i => ∫ n : ℕ,
      (∏ j : Fin r, integerPhase (θ j) (F (σ i) (X i n j))) ∂P i) atTop
      (𝓝 (∏ j : Fin r, gaussianFactor g (θ j) t)) := by
  let νs : ℕ → ProbabilityMeasure (Fin r → ℝ) := fun i =>
    ⟨(P i).map (X i),
      (Measure.isProbabilityMeasure_map_iff (hX.forall_aemeasurable i)).mpr inferInstance⟩
  have hweak : Tendsto νs atTop (𝓝 (shiftedGaussianVectorLaw r t)) := hX.tendsto
  have hconv := changingProfilesWeakLimit hF hg hstab hweak
    (shiftedGaussianVectorAtomless r t)
  have hchar := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    hconv (profileCharacter θ)
  have hleft (i : ℕ) :
      (∫ z : Fin r → ℤ, profileCharacter θ z ∂
        ((νs i).map (fun x : Fin r → ℝ => fun j => F (σ i) (x j))
          : Measure (Fin r → ℤ))) =
      ∫ n : ℕ, (∏ j : Fin r, integerPhase (θ j) (F (σ i) (X i n j))) ∂P i := by
    have hvec : Measurable (fun x : Fin r → ℝ => fun j => F (σ i) (x j)) :=
      Measurable.of_eval fun j => (hF (σ i)).comp (measurable_pi_apply j)
    have hc := (profileCharacter θ).continuous.measurable
    change (∫ z : Fin r → ℤ, profileCharacter θ z ∂
      Measure.map (fun x : Fin r → ℝ => fun j => F (σ i) (x j)) ((P i).map (X i))) = _
    rw [integral_map hvec.aemeasurable hc.aestronglyMeasurable]
    have hcomp : Measurable (fun x : Fin r → ℝ =>
        profileCharacter θ (fun j => F (σ i) (x j))) := by
      simpa only [Function.comp_def] using hc.comp hvec
    rw [integral_map (hX.forall_aemeasurable i) hcomp.aestronglyMeasurable]
    rfl
  simpa only [hleft, profileCharacterGaussianIntegral hg θ t] using hchar

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.shiftedGaussianVectorLawEqPi
#print axioms LambertDigits.Profiles.Adaptive.shiftedGaussianVectorMarginal
#print axioms LambertDigits.Profiles.Adaptive.shiftedGaussianVectorAtomless
#print axioms LambertDigits.Profiles.Adaptive.profileCharacterApply
#print axioms LambertDigits.Profiles.Adaptive.profileCharacterGaussianIntegral
#print axioms LambertDigits.Profiles.Adaptive.changingProfilesCharacteristicLimit
