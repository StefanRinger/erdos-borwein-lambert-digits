import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CellCoverageMean
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReserveParameter

/-! The literal paper parameters discharge all hypotheses in the actual
cell coverage average, including the shared reserve threshold. -/
namespace LambertDigits.Resonance.Geometry.Converse
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology
noncomputable section

namespace ExponentialData
variable {a:ℕ} {d:MStarData a} (C:ExponentialData d)

theorem actual_cell_coverage_mean_of_paperParameters {eta angle:ℝ} {B:ℕ}
    (h:C.PaperParameter eta B) (heta:0<eta) (hB:2≤B) (ha:0<angle)
    (hcoeff:C.coefficientsIdentity) :
    ∃A:ℝ,0≤A ∧ ∀ᶠ Y in atTop, ∀k:ℕ, ∀r:C.Dilation Y,
      ∀c:↥(C.actualCellNumbers Y angle),
      let H:=ExponentialParameters.cellH d Y
      let K:=cellWindowLength angle (ExponentialParameters.mu d Y)
        (ExponentialParameters.vbar d Y) H c
      let L0:=ExponentialParameters.L0 Y
      let I:ℝ:=((H/(k+L0):ℕ):ℝ)
      let m:ℝ:=(K:ℝ)*ExponentialParameters.varrho Y
      let τ:=ExponentialParameters.reserveThreshold d angle Y
      I*(1-7/m-exp (-(m/2*L0*centralPoissonConstant/(H:ℝ)))-
        8/(m*centralPoissonConstant))-(1+I/τ)*m*ExponentialParameters.memberOutBound A Y ≤
      uniformMean (fun s:Fin (C.Q Y)=>
        ∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
          (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) angle
            (ExponentialParameters.vbar d Y) L0 k τ z.2 (r,c):ℝ)) := by
  obtain ⟨A,hA,hmask⟩ := C.actual_member_loss_eventually h heta hB hcoeff
  refine ⟨A,hA,?_⟩
  filter_upwards [hmask,C.actual_cell_coverage_mean_eventually (C.mean_tendsto_of_paperParameters h),
    ExponentialParameters.AP_size_eventually,ExponentialParameters.vbar_lt_mu_eventually d,
    (ExponentialParameters.cellH_tendsto d).eventually_gt_atTop 0,
    ExponentialParameters.cellWindowLength_comparable_eventually d ha,
    ExponentialParameters.cellWindowLength_large_eventually d ha 1,
    ExponentialParameters.memberOutBound_nonneg_eventually hA]
    with Y hm hc hAP hv hH hKbounds hKpos hp
  intro k r c
  have hQ:0<C.Q Y := by rw [h.Q_eq]; exact ExponentialParameters.Q_pos Y
  have hN:2*C.Q Y≤C.scale Y := by simpa only [h.Q_eq,C.scale_eq_paper h] using hAP
  have hLJ:C.L Y≤C.J Y := by rw [h.L_eq,h.J_eq]; exact Nat.le_add_right _ _
  have hr:0<(r:ℕ) := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp r.property).1
  have hdiv:(r:ℕ)*roughPeriod (C.D Y)∣C.Q Y := by
    rw [h.Q_eq,ExponentialParameters.Q,← h.D_eq]
    exact dilation_mul_roughPeriod_dvd_modulus hr (mem_Ioc.mp r.property).2
  have hrho:roughDensity (C.D Y)=ExponentialParameters.varrho Y := by
    rw [h.D_eq,roughDensity_eq]
    rfl
  have hH':0<poissonCellHeight (C.mean Y) := by simpa only [C.mean_eq_paper h,ExponentialParameters.cellH] using hH
  have hv':(ExponentialParameters.vbar d Y:ℝ)<C.mean Y := by rw [C.mean_eq_paper h]; exact hv
  have hK':0<cellWindowLength angle (C.mean Y) (ExponentialParameters.vbar d Y)
      (poissonCellHeight (C.mean Y)) c := by
    rw [C.mean_eq_paper h]
    exact hKpos _ _
  have hreserve:4*ExponentialParameters.reserveThreshold d angle Y≤
      ((cellWindowLength angle (C.mean Y) (ExponentialParameters.vbar d Y)
          (poissonCellHeight (C.mean Y)) c:ℝ)*roughDensity (C.D Y)/2)*centralPoissonConstant := by
    rw [C.mean_eq_paper h,hrho]
    apply reserveThreshold_mean_bound ha (ExponentialParameters.varrho_pos Y).le
      (Nat.cast_nonneg _) (hKbounds (ExponentialParameters.vbar d Y) c).1
    apply le_of_eq
    dsimp only [ExponentialParameters.cellH]
    ring
  have hh := hc angle (ExponentialParameters.vbar d Y) (ExponentialParameters.L0 Y) k r c
    (ExponentialParameters.reserveThreshold d angle Y) (ExponentialParameters.memberOutBound A Y)
    hQ hN ha (ExponentialParameters.vbar_nonneg d Y) hv' hH' hLJ hdiv hK'
    (ExponentialParameters.reserveThreshold_pos d ha hH) hp hreserve
    (fun s hs j hj=>hm s hs r j (mem_filter.mp hj).2)
  simpa only [C.mean_eq_paper h,hrho,ExponentialParameters.cellH] using hh

#print axioms actual_cell_coverage_mean_of_paperParameters
end ExponentialData
end
end LambertDigits.Resonance.Geometry.Converse
