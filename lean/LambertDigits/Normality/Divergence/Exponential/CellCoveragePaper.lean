import LambertDigits.Normality.Divergence.Exponential.CellCoverageMean
import LambertDigits.Normality.Divergence.Exponential.CellWindows
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReserveParameter

/-! The literal paper parameters discharge all hypotheses in the actual
cell coverage average, including the shared reserve threshold. -/
namespace LambertDigits.Normality.Divergence.Exponential
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
noncomputable section

namespace ModelData
variable {a:ℕ} {d:MStarDataDiv a} (C:ModelData d)

/-- Paper: lem:coverage (Lemma F.18), the actual common parameters discharge the finite cell-covering hypotheses.
-/
theorem actual_cell_coverage_mean_of_paperParameters {angle:ℝ} {B:ℕ}
    (h:C.PaperParameters B) (hB:2≤B) (ha:0<angle)
    (hcoeff:C.CoefficientIdentity) :
    ∃A:ℝ,0≤A ∧ ∀ᶠ Y in atTop, ∀k:ℕ, ∀r:C.Dilation Y,
      ∀c:↥(C.actualCellNumbers Y angle),
      let H:=ActiveParameters.cellH d Y
      let K:=cellWindowLength angle (ActiveParameters.mu d Y)
        (ActiveParameters.vbar d Y) H c
      let L0:=ActiveParameters.L0 d Y
      let I:ℝ:=((H/(k+L0):ℕ):ℝ)
      let m:ℝ:=(K:ℝ)*ActiveParameters.varrho d Y
      let τ:=ActiveParameters.reserveThreshold d angle Y
      I*(1-7/m-exp (-(m/2*L0*centralPoissonConstant/(H:ℝ)))-
        8/(m*centralPoissonConstant))-(1+I/τ)*m*ActiveParameters.memberOutBound d A Y ≤
      uniformMean (fun s:Fin (C.Q Y)=>
        ∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
          (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) angle
            (ActiveParameters.vbar d Y) L0 k τ z.2 (r,c):ℝ)) := by
  obtain ⟨A,hA,hmask⟩ := C.actual_member_loss_eventually h hB hcoeff
  refine ⟨A,hA,?_⟩
  filter_upwards [hmask,C.actual_cell_coverage_mean_eventually (C.mean_tendsto_of_paperParameters h),
    ActiveParameters.AP_size_eventually d,ActiveParameters.vbar_lt_mu_eventually d,
    (ActiveParameters.cellH_tendsto d).eventually_gt_atTop 0,
    ActiveParameters.cellWindowLength_comparable_eventually d ha,
    ActiveParameters.cellWindowLength_large_eventually d ha 1,
    ActiveParameters.memberOutBound_nonneg_eventually d hA]
    with Y hm hc hAP hv hH hKbounds hKpos hp
  intro k r c
  have hQ:0<C.Q Y := by rw [h.Q_eq]; exact ActiveParameters.Q_pos d Y
  have hN:2*C.Q Y≤C.scale Y := by simpa only [h.Q_eq,C.scale_eq_paper h] using hAP
  have hLJ:C.L Y≤C.J Y := by rw [h.L_eq,h.J_eq]; exact Nat.le_add_right _ _
  have hr:0<(r:ℕ) := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp r.property).1
  have hdiv:(r:ℕ)*roughPeriod (C.D Y)∣C.Q Y := by
    rw [h.Q_eq, MStarDataDiv.modulusNat, ← h.D_eq]
    exact dilation_mul_roughPeriod_dvd_modulus hr (mem_Ioc.mp r.property).2
  have hrho:roughDensity (C.D Y)=ActiveParameters.varrho d Y := by
    rw [h.D_eq,roughDensity_eq]
    rfl
  have hH':0<poissonCellHeight (C.mean Y) := by simpa only [C.mean_eq_paper h,ActiveParameters.cellH] using hH
  have hv':(ActiveParameters.vbar d Y:ℝ)<C.mean Y := by rw [C.mean_eq_paper h]; exact hv
  have hK':0<cellWindowLength angle (C.mean Y) (ActiveParameters.vbar d Y)
      (poissonCellHeight (C.mean Y)) c := by
    rw [C.mean_eq_paper h]
    exact hKpos _ _
  have hreserve:4*ActiveParameters.reserveThreshold d angle Y≤
      ((cellWindowLength angle (C.mean Y) (ActiveParameters.vbar d Y)
          (poissonCellHeight (C.mean Y)) c:ℝ)*roughDensity (C.D Y)/2)*centralPoissonConstant := by
    rw [C.mean_eq_paper h,hrho]
    apply reserveThreshold_mean_bound ha (ActiveParameters.varrho_pos d Y).le
      (Nat.cast_nonneg _) (hKbounds (ActiveParameters.vbar d Y) c).1
    apply le_of_eq
    dsimp only [ActiveParameters.cellH]
    ring
  have hh := hc angle (ActiveParameters.vbar d Y) (ActiveParameters.L0 d Y) k r c
    (ActiveParameters.reserveThreshold d angle Y) (ActiveParameters.memberOutBound d A Y)
    hQ hN ha (ActiveParameters.vbar_nonneg d Y) hv' hH' hLJ hdiv hK'
    (ActiveParameters.reserveThreshold_pos d ha hH) hp hreserve
    (fun s hs j hj=>hm s hs r j (mem_filter.mp hj).2)
  simpa only [C.mean_eq_paper h,hrho,ActiveParameters.cellH] using hh

#check actual_cell_coverage_mean_of_paperParameters
#print axioms actual_cell_coverage_mean_of_paperParameters
end ModelData
end
end LambertDigits.Normality.Divergence.Exponential
