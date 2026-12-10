import LambertDigits.Arithmetic.Model.IntensityLowerValue
import LambertDigits.Additive.Model.TameParameters

/-!
# Original plus-omega mean for every fixed positive retained fraction

The existing plus proof of the lower intensity threshold is generalized
from eta=1/2 to each fixed 0<eta≤1/2, just as in the existing minus proof.
All intermediate plus-field theorems already allow this same eta.
The original real scale, actual coupling and original target lists are kept.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:arith-merged-mean (Equation B.49), the actual plus-omega
model intensity has a uniform lower threshold for every fixed positive
retained dilation fraction and every original admissible coupling. -/
theorem plusOmegaMeanLowerThreshold (η : ℝ) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - ε ≤ (kernelField Y η (goodClass Y) K).b := by
  have hc := (tendsto_order.mp
    (central_normalization_tendsto η hη0 (by linarith))).1
      (1 - ε / 4) (by linarith)
  have hr := (tendsto_order.mp normalization_tendsto).2 2 (by norm_num)
  have hb := badClassMass_tendsto.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 8))
  have ht := poissonTailRate_tendsto.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 8))
  obtain ⟨Yd, hYd⟩ := deletion_mass_threshold_half η hη0 hη1
    (ε / 4) (by linarith)
  have hd : ∀ᶠ Y : ℝ in atTop, deletionMass Y η ≤ ε / 4 := eventually_atTop.mpr ⟨Yd, hYd⟩
  have hall : ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - ε ≤ (kernelField Y η (goodClass Y) K).b := by
    filter_upwards [hc, hr, hb, ht, hd, eventually_poissonTailCut_lower,
      eventually_x0_lt_ell, lambda_tendsto.eventually_ge_atTop 1,
      nu_tendsto.eventually_ge_atTop 1] with Y hcY hrY hbY htY hdY hsmall hm hlam hnu
    intro K
    have hdQ : ∀ d ∈ words Y η, d ∣ Q Y := by
      intro d hdword
      apply dvd_Q_of_le_D_sq hlam hnu (dilations_pos hdword)
      exact (dilations_le hdword).trans
        (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0))
    have hr2 : (I Y η : ℝ) / J Y η ≤ 2 := by
      rw [normalization_eq Y η hη0 (by linarith) hm]
      exact hrY.le
    have hbadcost := mul_le_mul hr2 hbY (badClassMass_nonneg Y) (by norm_num : (0 : ℝ) ≤ 2)
    have htailcost := mul_le_mul hr2 htY (poissonTailRate_nonneg Y) (by norm_num : (0 : ℝ) ≤ 2)
    have hlower := intensity_lower_value_finite Y η K hdQ hsmall.1
      (poissonTailRate Y) (poissonTailRate_nonneg Y) (fun s i => by
        simpa only [poissonTailCut] using model_coupling_poisson_tail Y s (K s) i)
    linarith
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hall
  exact ⟨max 1 Y₁, le_max_left _ _, fun Y hY => hY₁ Y ((le_max_right _ _).trans hY)⟩

/-- Paper: eq:arith-merged-mean (Equation B.49), the actual unmarked
plus-omega field has intensity tending to one for every fixed positive
retained dilation fraction, on the original real source scale. -/
theorem plusOmegaMergedMeanTendsto {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (J Y η) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η (goodClass Y) K) :
    Tendsto (fun Y : ℝ => (F Y).b) l (𝓝 1) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨Y₀, _, hY₀⟩ := plusOmegaMeanLowerThreshold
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
    exact lt_of_le_of_lt (LambertDigits.Arithmetic.Model.PaperArray.kernel_field_intensity Y η hηhalf hdQ
      (goodClass Y) K) hrY

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.plusOmegaMeanLowerThreshold
#print axioms LambertDigits.Foundations.Analytic.plusOmegaMergedMeanTendsto
