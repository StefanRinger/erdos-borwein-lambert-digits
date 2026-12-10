import LambertDigits.Foundations.Analytic.MergedMeanIdentity

/-! the full real-scale intensity of the original merged support field.
Provenance: real-filter/actual-model packaging follows
LambertDigits.NumberFields.Galois/ResonanceUSingleMoments.lean, limit_first_moment. The proof here
uses the original support average and the existing uniform unmarked
deficit; it does not infer a support mean from a weighted collision target.
All coupling quantifiers use the fixed canonical predicate LambertDigits.Additive.Model.TameModel.goodClass.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Foundations.Analytic
open LambertDigits.NumberFields.Galois LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: eq:arith-merged-mean (Equation B.49), the original pre-deletion
support mean, divided by the literal merged-cell count, tends to delta. -/
theorem mergedSupportSourceMeanTendsto (r C : ℕ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun Y : ℝ => mergedSupportSourceMean d C Y η /
      LambertDigits.Additive.Model.TameParameters.J C Y η) atTop (𝓝 d.supportDensity) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hquarter : 0 < ε / 4 := by positivity
  have hratio : Tendsto (fun Y : ℝ =>
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
        d.supportDensity) atTop (𝓝 d.supportDensity) := by
    simpa only [one_mul] using
      (LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη hη1).mul_const d.supportDensity
  filter_upwards [d.initialClippedSupportMean_uniform r (ε / 4) hquarter,
    hratio.eventually (Metric.ball_mem_nhds _ hquarter),
    (LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη hη1).eventually
      (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1]
      with Y hlocal hcenter hI hx hlam hnu
  have haQ : ∀ a ∈ words Y η, a ∣ Q Y := by
    intro a ha
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos ha)
      ((dilations_le ha).trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
        (by decide : (2 : ℕ) ≠ 0)))
  have herror := mergedSupportSourceMeanError d C Y η (ε / 4) haQ
    (fun a ha j => (hlocal a (dilations_pos ha) (dilations_le ha) j).le)
  have hJ : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.J C Y η := by
    exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hx
  have hdev : |mergedSupportSourceMean d C Y η / LambertDigits.Additive.Model.TameParameters.J C Y η -
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
        d.supportDensity| ≤ ε / 2 := by
    rw [show mergedSupportSourceMean d C Y η / LambertDigits.Additive.Model.TameParameters.J C Y η -
        ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
          d.supportDensity =
        (mergedSupportSourceMean d C Y η -
          (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * d.supportDensity) /
            LambertDigits.Additive.Model.TameParameters.J C Y η by ring,
      abs_div, abs_of_pos hJ]
    calc
      _ ≤ ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * (ε / 4)) /
          LambertDigits.Additive.Model.TameParameters.J C Y η :=
        div_le_div_of_nonneg_right herror hJ.le
      _ = ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
          LambertDigits.Additive.Model.TameParameters.J C Y η) * (ε / 4) := by ring
      _ ≤ 2 * (ε / 4) := mul_le_mul_of_nonneg_right hI hquarter.le
      _ = ε / 2 := by ring
  have hcenter' : |((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
      LambertDigits.Additive.Model.TameParameters.J C Y η) * d.supportDensity - d.supportDensity| < ε / 4 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hcenter
  obtain ⟨hdevlo, hdevhi⟩ := abs_le.mp hdev
  obtain ⟨hcenterlo, hcenterhi⟩ := abs_lt.mp hcenter'
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

/-- Paper: eq:arith-merged-mean (Equation B.49), the full merged mean
converges uniformly over all original couplings at the same real scale. -/
theorem mergedMeanUniformlyEventually (r C : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C) {η : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        |(field d r C Y η (goodClass C Y) K).b - d.supportDensity| < ε := by
  have hthird : 0 < ε / 3 := by positivity
  filter_upwards [
    (mergedSupportSourceMeanTendsto d r C hη (by linarith)).eventually
      (Metric.ball_mem_nhds _ hthird),
    PartiallyActiveField.hitMean_deficit_eventually d r C hr hC htC η hη hηhalf
      (ε / 3) hthird] with Y hmean hdeficit
  intro K
  have hmean' : |mergedSupportSourceMean d C Y η / LambertDigits.Additive.Model.TameParameters.J C Y η -
      d.supportDensity| < ε / 3 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hmean
  obtain ⟨hmeanlo, hmeanhi⟩ := abs_lt.mp hmean'
  obtain ⟨hloss0, hloss⟩ := mergedFieldMeanLoss d r C hr Y η K
  have hdef := (hdeficit K).2
  apply abs_lt.mpr
  constructor <;> linarith

/-- Paper: eq:arith-merged-mean (Equation B.49), every eventually actual
canonical merged-field family has full support intensity delta on every
cofinal real scale. The model witness identifies the field, not its mean. -/
theorem actualMergedMeanTendsto (r C : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C) {η : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ,
      ReadField (Fin (Q Y)) (LambertDigits.Additive.Model.TameParameters.J C Y η) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = field d r C Y η (goodClass C Y) K) :
    Tendsto (fun Y => (F Y).b) l (𝓝 d.supportDensity) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hmodel,
    (mergedMeanUniformlyEventually d r C hr hC htC hη hηhalf ε hε).filter_mono hl]
      with Y hY hbound
  obtain ⟨K, hF⟩ := hY
  rw [hF, Real.dist_eq]
  exact hbound K

#print axioms mergedSupportSourceMeanTendsto
#print axioms mergedMeanUniformlyEventually
#print axioms actualMergedMeanTendsto
end LambertDigits.Foundations.Analytic
