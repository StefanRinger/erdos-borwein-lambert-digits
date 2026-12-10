import LambertDigits.Binary.ProxyModelBudget
import LambertDigits.Binary.PoissonCircleGeneral
import LambertDigits.Foundations.Canonical.Binary.SequenceCircle
import LambertDigits.Foundations.Canonical.Binary.ProxyAtomless
import Mathlib.Data.Finsupp.Encodable

/-! # The actual general-local Poisson circle law

The construction and all Fourier coefficients are proved for the literal
rates and jumps. They use no correlation import. Atomlessness
is a separate statement; nonnormality from the scale law only needs the
already proved first Fourier coefficient.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace LambertDigits.Binary

theorem measurable_proxyCircleSum {c r t : ℕ} (d : GeneralLocalData (c ^ t)) :
    Measurable (proxyCircleSum (r := r) d) :=
  measurable_poissonCircleSeries (proxyJump (r := r) d)

instance proxyCircleMeasure_isProbability {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (ψ : ℕ) :
    IsProbabilityMeasure (proxyCircleMeasure (r := r) d ψ) := by
  change IsProbabilityMeasure
    (poissonCircleLaw (proxyRate (r := r) d ψ) (proxyJump (r := r) d))
  infer_instance

theorem proxyJump_summable_norm_ae {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    ∀ᵐ ω ∂proxyPoissonProduct (r := r) d ψ,
      Summable (fun i : ProxyIndex r =>
        ‖(((ω i : ℝ) * proxyJump d i : ℝ) : UnitAddCircle)‖) :=
  poissonCircleTerm_summable_norm_ae (proxyRate d ψ) (proxyJump d)
    (proxy_circle_budget_summable d hc hr ht ψ)

theorem proxyJump_summable_ae {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    ∀ᵐ ω ∂proxyPoissonProduct (r := r) d ψ,
      Summable (fun i : ProxyIndex r =>
        (((ω i : ℝ) * proxyJump d i : ℝ) : UnitAddCircle)) :=
  poissonCircleTerm_summable_ae (proxyRate d ψ) (proxyJump d)
    (proxy_circle_budget_summable d hc hr ht ψ)

/-- Equation (res-general-fourier) for the actual probability law. -/
theorem proxyCircleMeasure_fourier {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) (h : ℤ) :
    LambertDigits.Digits.Laws.circleFourier (proxyCircleMeasure (r := r) d ψ) h =
      Complex.exp (∑' i, proxyFourierTerm (r := r) d ψ h i) :=
  poissonCircleLaw_fourier (proxyRate d ψ) (proxyJump d)
    (proxy_circle_budget_summable d hc hr ht ψ) h

theorem proxyCircleMeasure_fourier_ne_zero {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ : ℕ) (h : ℤ) :
    LambertDigits.Digits.Laws.circleFourier (proxyCircleMeasure (r := r) d ψ) h ≠ 0 := by
  rw [proxyCircleMeasure_fourier d hc hr ht ψ h]
  exact Complex.exp_ne_zero _

/-- Only atomlessness remains to assemble every clause of the model. -/
theorem generalModelProperties_of_atomless {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hAtom : ∀ ψ : ℕ, ψ < phasePeriod r t →
      NullSingletonClass (proxyCircleMeasure (r := r) d ψ)) :
    generalModelProperties (r := r) d := by
  intro ψ hψ
  exact ⟨inferInstance, hAtom ψ hψ, fun h =>
    ⟨proxy_fourier_summable d hc hr ht ψ h,
      proxyCircleMeasure_fourier d hc hr ht ψ h⟩⟩

/-- Every clause of the literal general-local probability model is proved. -/
theorem generalModelProperties_proved {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    generalModelProperties (r := r) d :=
  generalModelProperties_of_atomless d hc hr ht
    (fun ψ _ => proxyCircleMeasure_nullSingletonClass d hc hr ht ψ)

/-- The nonnormality clause needs only the actual arithmetic scale limit;
the general-local probability model and its nonzero coefficient are proved. -/
theorem general_not_normal_of_scale {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hs : generalScaleLaw (r := r) d) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) := by
  obtain ⟨𝒴, h𝒴, hlim⟩ := hs
  have hq := phasePeriod_pos (r := r) ht
  have hB : 2 ≤ c ^ r := hc.trans (Nat.le_self_pow (by omega) c)
  apply not_normal_of_phase_fourier_scale_limit hB hq 0 (by norm_num : (1 : ℤ) ≠ 0)
    h𝒴 (proxyCircleMeasure_fourier_ne_zero d hc hr ht 0 1)
  exact phase_fourier_limit_of_weak _ _ _ _ (hlim 0 hq) 1

#print axioms generalModelProperties_proved
#print axioms proxyJump_summable_norm_ae
#print axioms proxyCircleMeasure_fourier
#print axioms proxyCircleMeasure_fourier_ne_zero
#print axioms general_not_normal_of_scale

end LambertDigits.Binary
