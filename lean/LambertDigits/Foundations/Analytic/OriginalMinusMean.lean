import LambertDigits.Arithmetic.Model.MinusIntensityLowerValue
import LambertDigits.Additive.Model.TameParameters

/-! the original minus-omega field on every fixed retained subfamily.
Proof packaging follows LambertDigits.Poisson.Hits.minus_intensity_tendsto,
using the existing general-eta lower bound and unchanged original field.
-/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: eq:arith-merged-mean (Equation B.49), the actual unmarked
minus-omega field has intensity one for every fixed positive retained
dilation fraction; the limit is on the original real source. -/
theorem minusOmegaMergedMeanTendsto {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (J Y η) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η (goodClass Y) K) :
    Tendsto (fun Y : ℝ => (F Y).b) l (𝓝 1) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨Y₀, _, hY₀⟩ := LambertDigits.Arithmetic.Model.MinusArray.model_intensity_lower_value_threshold_eta
      η hη hηhalf ((1 - a) / 2) (by linarith)
    filter_upwards [hF, (eventually_ge_atTop Y₀).filter_mono hl] with Y hFY hY
    obtain ⟨K, hK⟩ := hFY
    rw [hK]
    have hh := hY₀ Y hY K
    linarith
  · intro b hb
    have hratio : Tendsto (fun Y : ℝ => (I Y η : ℝ) / J Y η) atTop (𝓝 1) := by
      simpa only [LambertDigits.Additive.Model.TameParameters.I_one, LambertDigits.Additive.Model.TameParameters.J_one] using
        LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto 1 hη (by linarith : η ≤ 1)
    have hr := (tendsto_order.mp (hratio.mono_left hl)).2 b hb
    filter_upwards [hF, hr, (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
      (nu_tendsto.eventually_ge_atTop 1).filter_mono hl] with Y hFY hrY hlam hnu
    obtain ⟨K, hK⟩ := hFY
    rw [hK]
    have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
      intro a ha haD
      exact dvd_Q_of_le_D_sq hlam hnu ha
        (haD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
          (by decide : (2 : ℕ) ≠ 0)))
    exact lt_of_le_of_lt (LambertDigits.Arithmetic.Model.MinusArray.kernel_field_intensity Y η hηhalf hdQ
      (goodClass Y) K) hrY

#print axioms minusOmegaMergedMeanTendsto
end LambertDigits.Foundations.Analytic
