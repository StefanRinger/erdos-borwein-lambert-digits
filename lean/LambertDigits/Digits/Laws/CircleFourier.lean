import LambertDigits.Digits.Laws.Phases
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Fourier limits determine weak convergence on the circle

The transfer applies to finite positive measures and arbitrary index
filters. Zero frequency controls total masses. By density of
trigonometric polynomials, the other integer frequencies control
all continuous tests. Logarithmic weights are not changed.
-/

open Finset Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

/-- The Mathlib circle character has the same sign convention as the hit tests. -/
theorem fourier_unit_coe (k : ℤ) (x : ℝ) :
    fourier (T := (1 : ℝ)) k (x : UnitAddCircle) = phaseChar ((k : ℝ) * x) := by
  rw [fourier_coe_apply, phaseChar]
  congr 1
  push_cast
  ring

private theorem circle_continuousMap_integrable (μ : FiniteMeasure UnitAddCircle)
    (f : C(UnitAddCircle, ℂ)) : Integrable f (μ : Measure UnitAddCircle) :=
  (BoundedContinuousFunction.mkOfCompact f).integrable (μ : Measure UnitAddCircle)

/-- Uniform approximation of a circle test controls its integral. -/
theorem norm_circle_integral_sub_le (μ : FiniteMeasure UnitAddCircle)
    (f g : C(UnitAddCircle, ℂ)) :
    ‖(∫ z, f z ∂(μ : Measure UnitAddCircle)) -
      ∫ z, g z ∂(μ : Measure UnitAddCircle)‖ ≤
        ‖f - g‖ * (μ : Measure UnitAddCircle).real Set.univ := by
  rw [← integral_sub (circle_continuousMap_integrable μ f)
    (circle_continuousMap_integrable μ g)]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall (fun z =>
    (f - g).norm_coe_le_norm z))

/-- Main lemma: all integer Fourier tests force weak convergence of finite
positive circle measures. Total mass is included through k=0. -/
theorem finiteMeasure_tendsto_of_fourier {ι : Type*} {L : Filter ι}
    {μs : ι → FiniteMeasure UnitAddCircle} {ν : FiniteMeasure UnitAddCircle}
    (hfourier : ∀ k : ℤ,
      Tendsto (fun i => ∫ z, fourier (T := (1 : ℝ)) k z ∂(μs i : Measure UnitAddCircle)) L
        (𝓝 (∫ z, fourier (T := (1 : ℝ)) k z ∂(ν : Measure UnitAddCircle)))) :
    Tendsto μs L (𝓝 ν) := by
  have hspan : ∀ f ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
      Tendsto (fun i => ∫ z, f z ∂(μs i : Measure UnitAddCircle)) L
        (𝓝 (∫ z, f z ∂(ν : Measure UnitAddCircle))) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      exact hfourier k
    | zero =>
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) L (𝓝 0))
    | add f g hf hg hfl hgl =>
      simpa only [ContinuousMap.coe_add, Pi.add_apply,
        integral_add (circle_continuousMap_integrable _ f) (circle_continuousMap_integrable _ g)]
        using hfl.add hgl
    | smul c f hf hfl =>
      simpa only [ContinuousMap.coe_smul, Pi.smul_apply, integral_smul]
        using hfl.const_smul c
  have hmass : Tendsto (fun i => (μs i : Measure UnitAddCircle).real Set.univ) L
      (𝓝 ((ν : Measure UnitAddCircle).real Set.univ)) := by
    have h := (Complex.continuous_re.tendsto _).comp (hfourier 0)
    simpa [Function.comp_def, fourier_zero, integral_const] using h
  let m : ℝ := (ν : Measure UnitAddCircle).real Set.univ
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hmassBound : ∀ᶠ i in L, (μs i : Measure UnitAddCircle).real Set.univ ≤ m + 1 :=
    ((tendsto_order.1 hmass).2 (m + 1) (by dsimp [m]; linarith)).mono (fun _ h => h.le)
  have hcontinuous (f : C(UnitAddCircle, ℂ)) :
      Tendsto (fun i => ∫ z, f z ∂(μs i : Measure UnitAddCircle)) L
        (𝓝 (∫ z, f z ∂(ν : Measure UnitAddCircle))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / (2 * (2 * m + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hfclosure : f ∈ closure
        (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) : Set C(UnitAddCircle, ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
      trivial
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hfclosure δ hδ
    have hnfg : ‖f - g‖ < δ := by simpa only [dist_eq_norm] using hfg
    have hgsmall := (Metric.tendsto_nhds.1 (hspan g hg)) (ε / 2) (by positivity)
    filter_upwards [hmassBound, hgsmall] with i hi hgi
    have hleft : dist (∫ z, f z ∂(μs i : Measure UnitAddCircle))
        (∫ z, g z ∂(μs i : Measure UnitAddCircle)) ≤ δ * (m + 1) := by
      rw [dist_eq_norm]
      calc
        _ ≤ ‖f - g‖ * (μs i : Measure UnitAddCircle).real Set.univ :=
          norm_circle_integral_sub_le (μs i) f g
        _ ≤ δ * (μs i : Measure UnitAddCircle).real Set.univ :=
          mul_le_mul_of_nonneg_right hnfg.le measureReal_nonneg
        _ ≤ δ * (m + 1) := mul_le_mul_of_nonneg_left hi hδ.le
    have hright : dist (∫ z, g z ∂(ν : Measure UnitAddCircle))
        (∫ z, f z ∂(ν : Measure UnitAddCircle)) ≤ δ * m := by
      rw [dist_comm, dist_eq_norm]
      exact (norm_circle_integral_sub_le ν f g).trans
        (mul_le_mul_of_nonneg_right hnfg.le hm0)
    have hδsum : δ * (m + 1) + δ * m = ε / 2 := by
      dsimp [δ]
      field_simp
      <;> ring
    calc
      dist (∫ z, f z ∂(μs i : Measure UnitAddCircle))
          (∫ z, f z ∂(ν : Measure UnitAddCircle))
        ≤ dist (∫ z, f z ∂(μs i : Measure UnitAddCircle))
            (∫ z, g z ∂(μs i : Measure UnitAddCircle)) +
          (dist (∫ z, g z ∂(μs i : Measure UnitAddCircle))
            (∫ z, g z ∂(ν : Measure UnitAddCircle)) +
          dist (∫ z, g z ∂(ν : Measure UnitAddCircle))
            (∫ z, f z ∂(ν : Measure UnitAddCircle))) :=
          (dist_triangle _ (∫ z, g z ∂(μs i : Measure UnitAddCircle)) _).trans
            (add_le_add le_rfl (dist_triangle _ (∫ z, g z ∂(ν : Measure UnitAddCircle)) _))
      _ < δ * (m + 1) + (ε / 2 + δ * m) :=
        add_lt_add_of_le_of_lt hleft (add_lt_add_of_lt_of_le hgi hright)
      _ = ε := by linarith
  apply (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).2
  intro f
  exact hcontinuous f.toContinuousMap

end
end LambertDigits.Digits.Laws
