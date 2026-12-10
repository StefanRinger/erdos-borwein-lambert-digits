import LambertDigits.NumberFields.Binary.Law.Doubled.Rates
import LambertDigits.NumberFields.Binary.Law.Doubled.OriginalLowModelLink
import LambertDigits.NumberFields.Binary.Law.Doubled.OriginalFixedModel

/-! # Doubled width: The complete low-frequency limit for the original marks

A growing exact record is used before the source coupling. The model is
then compared to one fixed record using its absolute summed kernel mass.
The fixed record is chosen before the source limit, and its exact class
square sum tends to the collision constant of the original data.
-/
noncomputable section
open LambertDigits.NumberFields.Binary.Law.WeightedPoisson
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Binary.Law.Doubled
variable {c t : ℕ} (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)

/-- the full low-frequency
limit in the common proof of prop:res-collision-upper (Proposition 3.4).
Both original marks, all phase cross terms, and the actual real source
are retained. No pair-moment approximation is assumed.
-/
theorem originalArcLowUniform {r : ℕ} (hr : 0 < r) (R γ : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖originalArcLowContribution d r R γ X u -
        (d.collisionConstant r R γ : ℂ)‖ ≤ ε := by
  obtain ⟨C, hC, hReplace⟩ := originalModelReplacementBound
  have hCapError : Tendsto (fun v : ℕ => (6 * (t : ℝ) * C) *
      LambertDigits.Binary.badTypeError v (2 * v)) atTop (𝓝 0) := by
    simpa using LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.const_mul (6 * (t : ℝ) * C)
  have hConstant : Tendsto (fun v : ℕ =>
      ‖((t : ℂ) / r / 2) * periodicWeightMean (d.markPeriod r v (2 * v))
        (originalPeriodicWeight d r R γ v (2 * v)) -
        (d.collisionConstant r R γ : ℂ)‖) atTop (𝓝 0) := by
    simpa using ((originalPeriodicCollisionConstantTendsto d r R γ).sub_const
      (d.collisionConstant r R γ : ℂ)).norm
  have hChoose : ∀ᶠ v : ℕ in atTop,
      d.factors.S₀.sup id ≤ v ∧
      (6 * (t : ℝ) * C) * LambertDigits.Binary.badTypeError v (2 * v) ≤ ε / 8 ∧
      ‖((t : ℂ) / r / 2) * periodicWeightMean (d.markPeriod r v (2 * v))
        (originalPeriodicWeight d r R γ v (2 * v)) -
        (d.collisionConstant r R γ : ℂ)‖ ≤ ε / 4 := by
    filter_upwards [eventually_ge_atTop (d.factors.S₀.sup id),
      hCapError.eventually (ge_mem_nhds (show 0 < ε / 8 by linarith)),
      hConstant.eventually (ge_mem_nhds (show 0 < ε / 4 by linarith))]
      with v hv he hc
    exact ⟨hv, he, hc⟩
  obtain ⟨cap, hcap, hCapSmall, hConstSmall⟩ := hChoose.exists
  have hSfixed : ∀ p ∈ d.factors.S₀, p ≤ cap := by
    intro p hp
    exact (le_sup (f := id) hp).trans hcap
  have hDynamicError := hCapError.comp LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto
  filter_upwards [originalDynamicLowModelUniform d hr R γ (ε / 4) (by linarith),
    originalFixedModelUniform d hr R γ cap (2 * cap) (ε / 4) (by linarith),
    hDynamicError.eventually (ge_mem_nhds (show 0 < ε / 8 by linarith)),
    LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop (d.factors.S₀.sup id),
    doubleWidth_tendsto.eventually_ge_atTop 1,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2, eventually_H_le_sqrt]
    with X hFirst hFixed hDynSmall hP hL hroot hH
  intro u hu
  have hup : 0 < u := by linarith [hu.1]
  have hSdynamic : ∀ p ∈ d.factors.S₀, p ≤ P X := by
    intro p hp
    exact (le_sup (f := id) hp).trans hP
  let dynamic := originalLabelModelSum d r R γ (P X) (2 * P X)
    (d.middleMean X u) (doubleWidth X) u (Icc 1 (H X))
  let fixed := originalLabelModelSum d r R γ cap (2 * cap)
    (d.middleMean X u) (doubleWidth X) u (Icc 1 (H X))
  let mass : ℂ := ((t : ℂ) / r / 2) *
    periodicWeightMean (d.markPeriod r cap (2 * cap))
      (originalPeriodicWeight d r R γ cap (2 * cap))
  have hSecond : ‖dynamic - fixed‖ ≤ ε / 4 := by
    have hb := hReplace c t d r R γ (P X) (2 * P X) cap (2 * cap) hr
      hSdynamic hSfixed (d.middleMean X u) (doubleWidth X) u
      (d.middleMean_nonneg X u) hL hup (Icc 1 (H X))
      (fun b hb => (by exact_mod_cast (mem_Icc.mp hb).2 : (b : ℝ) ≤ H X).trans
        (hH.trans hu.1))
    change ‖dynamic - fixed‖ ≤ _ at hb
    apply hb.trans
    calc
      _ = (6 * (t : ℝ) * C) * LambertDigits.Binary.badTypeError (P X) (2 * P X) +
          (6 * (t : ℝ) * C) * LambertDigits.Binary.badTypeError cap (2 * cap) := by ring
      _ ≤ ε / 4 := by
        change (6 * (t : ℝ) * C) * LambertDigits.Binary.badTypeError (P X) (2 * P X) ≤ ε / 8 at hDynSmall
        linarith
  have hFirst' : ‖originalArcLowContribution d r R γ X u - dynamic‖ ≤ ε / 4 := hFirst u hu
  have hThird : ‖fixed - mass‖ ≤ ε / 4 := hFixed u hu
  have hFourth : ‖mass - (d.collisionConstant r R γ : ℂ)‖ ≤ ε / 4 := hConstSmall
  have htriangle1 := norm_sub_le_norm_sub_add_norm_sub
    (originalArcLowContribution d r R γ X u) dynamic (d.collisionConstant r R γ : ℂ)
  have htriangle2 := norm_sub_le_norm_sub_add_norm_sub
    dynamic fixed (d.collisionConstant r R γ : ℂ)
  have htriangle3 := norm_sub_le_norm_sub_add_norm_sub
    fixed mass (d.collisionConstant r R γ : ℂ)
  linarith

end LambertDigits.NumberFields.Binary.Law.Doubled
