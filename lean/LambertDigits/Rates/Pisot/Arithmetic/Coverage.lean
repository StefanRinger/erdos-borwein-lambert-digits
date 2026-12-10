import LambertDigits.Rates.Pisot.Arithmetic.Members
import LambertDigits.Rates.ArithmeticWindows
import LambertDigits.Rates.CoverageFinite
import LambertDigits.Rates.ArithmeticMeanScore
import LambertDigits.Normality.Divergence.Exponential.CellCoverageMean

/-! Complete arithmetic cell and global coverage at the optimized cutoff. -/
namespace LambertDigits.Rates.Pisot.Arithmetic
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Rates.Arithmetic
open LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology
noncomputable section
variable {a:ℕ} {d:LambertDigits.Normality.Divergence.MStarDataDiv a} (C:ModelData d)

/-- The literal optimized parameters discharge the genuine cell coverage estimate. -/
theorem actual_cell_coverage_mean_of_optimizedParameters {angle:ℝ} {padding:ℝ}
    (h:HasOptimizedSignedParameters C padding) (hpadding:0≤padding) (ha:0<angle)
    (hcoeff:C.CoefficientIdentity) {K0 : ℝ} (hK0 : 0 < K0) :
    ∃A:ℝ,0≤A ∧ ∀ᶠ Y in atTop, ∀k:ℕ, ∀r:C.Dilation Y,
      ∀c:↥(C.actualCellNumbers Y angle),
      let H:=cellH d Y
      let K:=cellWindowLength angle (mu d Y)
        (vbar d Y) H c
      let L0:=L0 d K0 Y
      let I:ℝ:=((H/(k+L0):ℕ):ℝ)
      let m:ℝ:=(K:ℝ)*varrho d Y
      let τ:=reserveThreshold d angle Y
      I*(1-7/m-exp (-(m/2*L0*centralPoissonConstant/(H:ℝ)))-
        8/(m*centralPoissonConstant))-(1+I/τ)*m*memberOutBound d A K0 Y ≤
      uniformMean (fun s:Fin (C.Q Y)=>
        ∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
          (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) angle
            (vbar d Y) L0 k τ z.2 (r,c):ℝ)) := by
  obtain ⟨A,hA,hmask⟩ := actual_member_loss_eventually C h hpadding hcoeff hK0
  refine ⟨A,hA,?_⟩
  filter_upwards [hmask,C.actual_cell_coverage_mean_eventually (mean_tendsto_of_optimizedParameters C h),
    two_Q_le_N_eventually d,vbar_lt_mu_eventually d,
    (cellH_tendsto d).eventually_gt_atTop 0,
    cellWindowLength_comparable_eventually d ha,
    cellWindowLength_large_eventually d ha 1,
    Eventually.of_forall (memberOutBound_nonneg d hA K0)]
    with Y hm hc hAP hv hH hKbounds hKpos hp
  intro k r c
  have hQ:0<C.Q Y := by rw [h.Q_eq]; exact Q_pos d Y
  have hN:2*C.Q Y≤C.scale Y := by simpa only [h.Q_eq,scale_eq_optimized C h] using hAP
  have hLJ:C.L Y≤C.J Y := by rw [h.L_eq,h.J_eq]; exact Nat.le_add_right _ _
  have hr:0<(r:ℕ) := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp r.property).1
  have hdiv:(r:ℕ)*roughPeriod (C.D Y)∣C.Q Y := by
    rw [h.Q_eq, Q]
    change (r:ℕ)*roughPeriod (C.D Y) ∣ dilationCRTModulus (multiplicativeD d padding Y)
    rw [← h.D_eq]
    exact dilation_mul_roughPeriod_dvd_modulus hr (mem_Ioc.mp r.property).2
  have hrho:roughDensity (C.D Y)=varrho d Y := by
    rw [h.D_eq,roughDensity_eq]
    rfl
  have hH':0<poissonCellHeight (C.mean Y) := by simpa only [mean_eq_optimized C h,cellH] using hH
  have hv':(vbar d Y:ℝ)<C.mean Y := by rw [mean_eq_optimized C h]; exact hv
  have hK':0<cellWindowLength angle (C.mean Y) (vbar d Y)
      (poissonCellHeight (C.mean Y)) c := by
    rw [mean_eq_optimized C h]
    exact hKpos _ _
  have hreserve:4*reserveThreshold d angle Y≤
      ((cellWindowLength angle (C.mean Y) (vbar d Y)
          (poissonCellHeight (C.mean Y)) c:ℝ)*roughDensity (C.D Y)/2)*centralPoissonConstant := by
    rw [mean_eq_optimized C h,hrho]
    apply reserveThreshold_mean_bound ha (varrho_pos d Y).le
      (Nat.cast_nonneg _) (hKbounds (vbar d Y) c).1
    apply le_of_eq
    dsimp only [cellH]
    ring
  have hh := hc angle (vbar d Y) (L0 d K0 Y) k r c
    (reserveThreshold d angle Y) (memberOutBound d A K0 Y)
    hQ hN ha (vbar_nonneg d Y) hv' hH' hLJ hdiv hK'
    (reserveThreshold_pos d ha hH) hp hreserve
    (fun s hs j hj=>hm s hs r j (mem_filter.mp hj).2)
  simpa only [mean_eq_optimized C h,hrho,cellH] using hh

/-- The actual selected source has the explicit global
coverage lower bound, including every finite rounding and mask loss. -/
theorem actual_global_coverage_of_optimizedParameters {angle : ℝ} {padding : ℝ}
    (h : HasOptimizedSignedParameters C padding) (hpadding : 0 ≤ padding) (ha : 0 < angle)
    (hcoeff : C.CoefficientIdentity) {K0 : ℝ} (hK0 : 0 < K0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y in atTop, ∀ k : ℕ,
      coverageCountLower C Y angle (L0 d K0 Y) k (memberOutBound d A K0 Y) ≤
        C.actualMeanPivotCount Y angle (vbar d Y) (L0 d K0 Y) k
          (reserveThreshold d angle Y) * (k + L0 d K0 Y : ℕ) /
            ((Fintype.card (C.Dilation Y) : ℝ) * C.L Y) := by
  obtain ⟨A,hA,hcover⟩ := actual_cell_coverage_mean_of_optimizedParameters C h hpadding ha hcoeff hK0
  refine ⟨A,hA,?_⟩
  filter_upwards [hcover, two_Q_le_N_eventually d, vbar_lt_mu_eventually d,
    (cellH_tendsto d).eventually_gt_atTop 0, cellWindowLength_comparable_eventually d ha,
    d.wordLengthNat_tendsto.eventually_gt_atTop 0] with Y hc hAP hv hH hK hL
  intro k
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact Q_pos d Y
  have hN : 2 * C.Q Y ≤ C.scale Y := by simpa only [h.Q_eq,scale_eq_optimized C h] using hAP
  have hD : 0 < C.D Y := by rw [h.D_eq]; exact D_pos d Y
  have hL' : 0 < C.L Y := by simpa only [h.L_eq] using hL
  have hv' : (vbar d Y : ℝ) < C.mean Y := by rw [mean_eq_optimized C h]; exact hv
  have hH' : 0 < poissonCellHeight (C.mean Y) := by
    simpa only [mean_eq_optimized C h, cellH] using hH
  have hrho : roughDensity (C.D Y) = varrho d Y := by
    rw [h.D_eq, roughDensity_eq_varrho]
  have hreserve : coverageReserve angle (roughDensity (C.D Y))
      (poissonCellHeight (C.mean Y)) = reserveThreshold d angle Y := by
    rw [mean_eq_optimized C h, hrho]
    rfl
  have hh := actualMeanPivotCount_lower_from_cells C Y (vbar d Y) (L0 d K0 Y) k ha
    (vbar_nonneg d Y) hv' hH' hD hL' hQ hN (memberOutBound_nonneg d hA K0 Y)
    (fun c => by simpa only [mean_eq_optimized C h, cellH] using (hK (vbar d Y) c).1)
    (fun r c => by
      simpa only [mean_eq_optimized C h, hrho, cellH, coverageReserve, reserveThreshold,
        ModelData.actualCellMean]
        using hc k r c)
  simpa only [hreserve] using hh

end
end LambertDigits.Rates.Pisot.Arithmetic

#print axioms LambertDigits.Rates.Pisot.Arithmetic.actual_cell_coverage_mean_of_optimizedParameters
#print axioms LambertDigits.Rates.Pisot.Arithmetic.actual_global_coverage_of_optimizedParameters
