import LambertDigits.MultiValue.Model.Exponential.ActualCellCoverageMean
import LambertDigits.MultiValue.Model.Exponential.MembershipModel
import LambertDigits.MultiValue.Model.Pisot.AdaptiveWindows
import LambertDigits.MultiValue.Model.Exponential.CoverageErrors
import LambertDigits.MultiValue.Model.Exponential.OverallMean
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReserveParameter

/-! # Closed coverage of the actual adaptive full-card cells

the paper parameters discharge the literal
Poisson, CRT, reserve and arithmetic membership conditions, uniformly
in the changing pivot class and all actual cells.
-/

noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
  LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical Topology

namespace LambertDigits.MultiValue.Model.Exponential.ModelData
open AdaptiveParameters
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- a single arithmetic mask constant suffices
for every real full-card cell of the adaptive construction.
-/
theorem real_adaptive_cell_coverage_mean (h : C.PaperParameters 2) {β : ℝ} (hβ : 1 < β)
    (hcoeff : C.CoefficientIdentity) (p : WindowPivot d) (κ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y in atTop,
      ∀ r : C.Dilation Y, ∀ c : ↥(C.actualCellNumbers Y (p.realSelection β κ Y)),
      let P := p.realSelection β κ Y
      let K := cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c
      let E := fullCoverageModelLoss (p.realAngleMax β) (fullCardLocalConstant p.varianceConstant)
        (varrho d Y) (p.cellH Y) (L0 d Y)
      (P.blocks : ℝ) * (1 - E) - (1 + (P.blocks : ℝ) / P.threshold) *
          (K : ℝ) * varrho d Y * MembershipParameters.memberOutBound d A Y ≤
        C.actualCellMean Y P (r, c) := by
  obtain ⟨A, hA, hmask⟩ := C.actual_member_loss_eventually h (by norm_num : 2 ≤ 2) hcoeff
  refine ⟨A, hA, ?_⟩
  have hmean : Tendsto (fun Y => C.mean Y (p.realSelection β κ Y).pivot) atTop atTop := by
    simp_rw [C.mean_eq_classWindowMass h]
    exact p.mean_tendsto
  filter_upwards [hmask,
    C.actual_cell_coverage_mean_eventually (p.realSelection β κ) p.varianceConstant
      p.varianceConstant_pos.le hmean,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.AP_size_eventually d.majorantModel,
    p.cellH_tendsto.eventually_ge_atTop 1,
    p.mean_le_two_cellH_sq_eventually,
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.L0_cast_tendsto d.majorantModel).eventually_ge_atTop
      (goodShiftConstant p.varianceConstant),
    p.weighted_variance_bound_eventually,
    p.realCellWindowLength_comparable_eventually hβ,
    p.realCellWindowLength_large_eventually hβ 1,
    MembershipParameters.memberOutBound_nonneg_eventually d hA]
    with Y hm hc hAP hH hμH hL0 hv hK hKpos hpout
  intro r c
  dsimp only
  let P := p.realSelection β κ Y
  let K := cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact d.modulusNat_pos Y
  have hN : 2 * C.Q Y ≤ C.scale Y := by
    simpa only [h.Q_eq, C.scale_eq_actual h] using hAP
  have hLJ : C.L Y ≤ C.J Y := by
    rw [h.L_eq, h.J_eq]
    exact Nat.le_add_right _ _
  have hr : 0 < (r : ℕ) := by have := (mem_Ioc.mp r.property).1; omega
  have hdiv : (r : ℕ) * roughPeriod (C.D Y) ∣ C.Q Y := by
    rw [h.Q_eq]
    change (r : ℕ) * roughPeriod (C.D Y) ∣ dilationCRTModulus (d.dilationNat Y)
    rw [← h.D_eq]
    exact dilation_mul_roughPeriod_dvd_modulus hr (mem_Ioc.mp r.property).2
  have hrho : roughDensity (C.D Y) = varrho d Y := by
    rw [h.D_eq, roughDensity_eq]
    rfl
  have hmeanfun : C.mean Y = d.classWindowMass (Y : ℝ) :=
    funext (C.mean_eq_classWindowMass h Y)
  have hpmean : C.mean Y P.pivot = p.mean Y := by
    rw [hmeanfun]
    rfl
  have hvariance : (∑ b : NonPivot P.pivot, P.theta b ^ 2 * C.mean Y b) ≤
      p.varianceConstant * C.mean Y P.pivot := by
    rw [hpmean]
    have hh := hv univ
    rw [sum_eq_pivot_add_other (p.classIndex Y)] at hh
    have hnonneg : 0 ≤ p.classWeight Y (p.classIndex Y) ^ 2 *
        d.classWindowMass (Y : ℝ) (p.classIndex Y) :=
      mul_nonneg (sq_nonneg _) (d.classWindowMass_nonneg _ _)
    have hs : (∑ b : NonPivot (p.classIndex Y),
        p.classWeight Y b ^ 2 * d.classWindowMass (Y : ℝ) b) ≤ p.varianceConstant * p.mean Y :=
      by linarith
    rw [hmeanfun]
    exact hs
  have hHr : (0 : ℝ) < p.cellH Y := by exact_mod_cast (show 0 < p.cellH Y by omega)
  have hρ := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y
  have hKlower : (p.cellH Y : ℝ) / (2 * p.realAngleMax β) ≤ (K : ℝ) :=
    (hK (P.effectiveMean (C.mean Y)) (P.center P.pivot) c).1
  have hKpositive : 0 < K := lt_of_lt_of_le Nat.zero_lt_one
    (hKpos (P.effectiveMean (C.mean Y)) (P.center P.pivot) c)
  have hτ : 0 < P.threshold := by
    exact mul_pos (mul_pos (p.realReserveConstant_pos hβ) hρ) hHr
  have hreserve : 4 * P.threshold ≤ ((K : ℝ) * roughDensity (C.D Y) / 2) *
      fullCardLocalConstant p.varianceConstant := by
    rw [hrho]
    have hh := mul_le_mul_of_nonneg_right hKlower
      (mul_nonneg hρ.le (fullCardLocalConstant_pos p.varianceConstant).le)
    have he : 4 * P.threshold =
        ((p.cellH Y : ℝ) / (2 * p.realAngleMax β)) *
          (varrho d Y * fullCardLocalConstant p.varianceConstant) / 2 := by
      dsimp only [P, WindowPivot.realSelection, WindowPivot.realReserveConstant]
      field_simp [(p.realAngleMax_pos hβ).ne']
      <;> ring
    rw [he]
    nlinarith
  have htotal : 0 ≤ P.totalMean (C.mean Y) := by
    rw [hmeanfun]
    exact p.realSelection_totalMean_nonneg β κ Y
  have hc' := hc hQ hN hH (p.L0_pos Y) (by rw [hpmean]; exact p.cellH_sq_le_mean Y)
    (by rw [hpmean]; exact hμH) hL0 hvariance (p.realAngle_pos hβ Y) htotal hLJ r hdiv c
    hKpositive (MembershipParameters.memberOutBound d A Y) hpout hτ hreserve
    (fun s hs j hj => hm s hs r j (mem_filter.mp hj).2)
  dsimp only at hc'
  rw [hrho] at hc'
  have he := full_cell_model_loss_le (p.realAngleMax_pos hβ)
    (fullCardLocalConstant_pos p.varianceConstant) hρ hHr
    (Nat.cast_nonneg (L0 d Y)) hKlower
  have hem := mul_le_mul_of_nonneg_left (show
      1 - fullCoverageModelLoss (p.realAngleMax β) (fullCardLocalConstant p.varianceConstant)
          (varrho d Y) (p.cellH Y) (L0 d Y) ≤
        1 - 7 / ((K : ℝ) * varrho d Y) -
          exp (-((K : ℝ) * varrho d Y / 2 * (L0 d Y : ℝ) *
            fullCardLocalConstant p.varianceConstant / p.cellH Y)) -
          8 / ((K : ℝ) * varrho d Y * fullCardLocalConstant p.varianceConstant) by linarith)
    (Nat.cast_nonneg P.blocks)
  have hfinal := sub_le_sub_right hem
    ((1 + (P.blocks : ℝ) / P.threshold) * (K : ℝ) * varrho d Y *
      MembershipParameters.memberOutBound d A Y)
  exact hfinal.trans (by
    convert hc' using 1 <;>
      first | rfl | (dsimp only [K, P, WindowPivot.realSelection]; ring))

#print axioms real_adaptive_cell_coverage_mean

end LambertDigits.MultiValue.Model.Exponential.ModelData
