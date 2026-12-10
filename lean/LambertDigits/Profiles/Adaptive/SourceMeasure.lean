import LambertDigits.Profiles.Adaptive.DiscreteLaw
import LambertDigits.Profiles.Adaptive.CounterEvents
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FunProp

/-! # Exact measures and finite selections of the actual arithmetic coupling

All statements preserve the full joint source. The independent coordinates
belong to its already proved Poisson marginal; the remainder is not made
independent of them.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Finset
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical Topology BigOperators NNReal
namespace LambertDigits.Profiles.Adaptive
open DiscreteLaw
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The entire second marginal of the actual arithmetic coupling.
-/
theorem ArithmeticCoupling.modelMeasure {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a) :
    (toMeasure C.law).map Prod.snd =
      Measure.pi (fun _ : Offset T => poissonMeasure ⟨mean P, mean_nonneg P⟩) := by
  rw [← toMeasureMap, C.model, windowPoissonToMeasure]

/-- Paper: prop:bounded (Proposition F.33), Step 2.
An injective finite coordinate selection preserves the complete product law.
-/
theorem productCoordinateSelection {I J A : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace A] (μ : I → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (e : J → I) (he : Function.Injective e) :
    (Measure.pi μ).map (fun z : I → A => fun j => z (e j)) =
      Measure.pi (fun j => μ (e j)) := by
  have hind : iIndepFun (fun i (z : I → A) => z i) (Measure.pi μ) := by
    simpa only [id_eq] using
      (iIndepFun_pi (μ := μ) (X := fun _ : I => (id : A → A))
        (fun _ => aemeasurable_id))
  have hsel := hind.precomp he
  have hmap := hsel.map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (e j)).aemeasurable)
  calc
    (Measure.pi μ).map (fun z : I → A => fun j => z (e j)) =
        Measure.pi (fun j => (Measure.pi μ).map (fun z : I → A => z (e j))) := hmap
    _ = Measure.pi (fun j => μ (e j)) := by
      congr 1
      funext j
      exact (measurePreserving_eval μ (e j)).map_eq

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The selected model coordinates on the unchanged coupling source.
-/
theorem ArithmeticCoupling.modelCoordinateMeasure {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a) (r : ℕ)
    (e : Fin r → Offset T) (he : Function.Injective e) :
    (toMeasure C.law).map
      (fun nz : ℕ × (Offset T → ℕ) => fun j => nz.2 (e j)) =
      Measure.pi (fun _ : Fin r => poissonMeasure ⟨mean P, mean_nonneg P⟩) := by
  calc
    (toMeasure C.law).map
        (fun nz : ℕ × (Offset T → ℕ) => fun j => nz.2 (e j)) =
      ((toMeasure C.law).map Prod.snd).map (fun z : Offset T → ℕ => fun j => z (e j)) := by
        symm
        rw [Measure.map_map (by fun_prop) measurable_snd]
        rfl
    _ = (Measure.pi (fun _ : Offset T =>
        poissonMeasure ⟨mean P, mean_nonneg P⟩)).map
        (fun z : Offset T → ℕ => fun j => z (e j)) := by
      rw [C.modelMeasure]
    _ = _ := productCoordinateSelection _ e he

namespace Window
open LambertDigits.Averages
open LambertDigits.Arithmetic.Model.PaperParameter (lambda)

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The literal uniform probability measure on the integers in (Y,2Y].
-/
def sourceMeasure (Y : ℝ) (hY : 2 ≤ Y) : Measure ℕ :=
  toMeasure (DiscreteDistribution.uniformFinsetLaw (source Y) (sourceNonempty hY))

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
instance sourceMeasureProbability (Y : ℝ) (hY : 2 ≤ Y) :
    IsProbabilityMeasure (sourceMeasure Y hY) := by
  unfold sourceMeasure
  infer_instance

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The exact original arithmetic marginal, with its finite-source normalization.
-/
theorem couplingSourceMeasure {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (C : ArithmeticCoupling Y (lambda Y) 1 (offsets B Y) (primeWindow Y) (0 : Fin 1)) :
    (toMeasure C.law).map Prod.fst = sourceMeasure Y hY := by
  rw [← toMeasureMap, couplingFirstLaw hY C]
  rfl

/-- Paper: prop:bounded (Proposition F.33), Step 2.
Events under the actual measure and the original finite sample agree exactly.
-/
theorem sourceMeasureEvent (Y : ℝ) (hY : 2 ≤ Y) (E : ℕ → Prop) :
    (sourceMeasure Y hY).real {n | E n} = sampleEvent (sourceSample Y hY) E := by
  rw [sourceMeasure, toMeasureRealEvent, uniformLawEvent]
  rfl

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The original complex sample is the integral under exactly the same measure.
-/
theorem sourceMeasureIntegral (Y : ℝ) (hY : 2 ≤ Y) (A : ℕ → ℂ) :
    (∫ n : ℕ, A n ∂sourceMeasure Y hY) = (sourceSample Y hY).complexMean A := by
  unfold sourceMeasure
  rw [integralToMeasure, tsum_eq_sum (s := source Y)]
  · simp only [sourceSample, Sample.complexMean, Sample.uniformOn]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [DiscreteDistribution.uniform_finset_law_mass, if_pos hn, Complex.real_smul]
  · intro n hn
    simp only [DiscreteDistribution.uniform_finset_law_mass, if_neg hn, zero_smul]

end Window
end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.ArithmeticCoupling.modelMeasure
#print axioms LambertDigits.Profiles.Adaptive.productCoordinateSelection
#print axioms LambertDigits.Profiles.Adaptive.ArithmeticCoupling.modelCoordinateMeasure
#print axioms LambertDigits.Profiles.Adaptive.Window.sourceMeasureProbability
#print axioms LambertDigits.Profiles.Adaptive.Window.couplingSourceMeasure
#print axioms LambertDigits.Profiles.Adaptive.Window.sourceMeasureEvent
#print axioms LambertDigits.Profiles.Adaptive.Window.sourceMeasureIntegral
