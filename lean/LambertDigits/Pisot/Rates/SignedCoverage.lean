import LambertDigits.Pisot.Rates.SignedMemberMask
import LambertDigits.Rates.Effective.CoverageRate
import LambertDigits.Rates.Pisot.Arithmetic.PivotRecord

/-! Explicit finite coverage on the actual signed forward source. -/
noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic LambertDigits.Rates.Effective
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Pisot.Rates
variable {a : ℕ} {d : MStarDataDiv a}
/-- `thm:rate-pisot`: finite actual coverage with the signed reading length.
-/
theorem signed_global_coverage_at (C : ModelData d) {padding : ℝ}
    (h : HasOptimizedSignedParameters C padding) {angle : ℝ} (ha : 0 < angle)
    (Y : ℕ) (K : ℝ) (hμ : 144 ≤ mu d Y)
    (hHangle : 2 * angle ≤ (cellH d Y : ℝ))
    (hAP : 2 * Q d Y ≤ N d Y) (hv : (vbar d Y : ℝ) < mu d Y)
    (hmask : ∀ s ∈ range (C.Q Y), ∀ r : C.Dilation Y,
      ∀ j : ↥(Ioc 0 (C.J Y)), RoughAt (C.D Y) (ceilIndex (r : ℕ) s + (j : ℕ)) →
        weightedEventMass (C.coupling Y s)
          {z | ¬C.PaperMember Y s (C.remainder Y s z.1)
            (vbar d Y) (L0 d K Y) r j} ≤ memberOutBound d 30 K Y)
    (k : ℕ) :
    coverageCountLower C Y angle (L0 d K Y) k (memberOutBound d 30 K Y) ≤
      C.actualMeanPivotCount Y angle (vbar d Y) (L0 d K Y) k
        (reserveThreshold d angle Y) * (k + L0 d K Y : ℕ) /
          ((Fintype.card (C.Dilation Y) : ℝ) * C.L Y) := by
  have hH : 0 < cellH d Y := poissonCellHeight_pos_of_large (by linarith : 36 ≤ mu d Y)
  have hK := cellWindowLength_comparable_at d ha Y hHangle (by omega : 1 ≤ cellH d Y)
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact Q_pos d Y
  have hN : 2 * C.Q Y ≤ C.scale Y := by
    simpa only [h.Q_eq, LambertDigits.Rates.Pisot.Arithmetic.scale_eq_optimized C h] using hAP
  have hD : 0 < C.D Y := by rw [h.D_eq]; exact D_pos d Y
  have hell : 0 < ell d Y := by
    have he := (d.activeScale_pos (Y : ℝ)).trans_le (lambda_le_ell d Y)
    exact_mod_cast he
  have hL : 0 < C.L Y := by simpa only [h.L_eq] using hell
  have hv' : (vbar d Y : ℝ) < C.mean Y := by rw [LambertDigits.Rates.Pisot.Arithmetic.mean_eq_optimized C h]; exact hv
  have hH' : 0 < poissonCellHeight (C.mean Y) := by
    simpa only [LambertDigits.Rates.Pisot.Arithmetic.mean_eq_optimized C h, cellH] using hH
  have hrho : roughDensity (C.D Y) = varrho d Y := by
    rw [h.D_eq, roughDensity_eq_varrho]
  have hreserve : coverageReserve angle (roughDensity (C.D Y))
      (poissonCellHeight (C.mean Y)) = reserveThreshold d angle Y := by
    rw [LambertDigits.Rates.Pisot.Arithmetic.mean_eq_optimized C h, hrho]
    rfl
  have hμC : 144 ≤ C.mean Y := by rw [LambertDigits.Rates.Pisot.Arithmetic.mean_eq_optimized C h]; exact hμ
  have hcover := LambertDigits.Rates.Effective.ModelData.actual_cell_coverage_mean_at C Y hμC
  have hcell (r : C.Dilation Y) (c : ↥(C.actualCellNumbers Y angle)) :
      let H := cellH d Y
      let Kcell := cellWindowLength angle (mu d Y) (vbar d Y) H c
      let I : ℝ := ((H / (k + L0 d K Y) : ℕ) : ℝ)
      let m : ℝ := (Kcell : ℝ) * varrho d Y
      let τ := reserveThreshold d angle Y
      I * (1 - 7 / m - exp (-(m / 2 * L0 d K Y * centralPoissonConstant / (H : ℝ))) -
        8 / (m * centralPoissonConstant)) -
          (1 + I / τ) * m * memberOutBound d 30 K Y ≤
        uniformMean (fun s : Fin (C.Q Y) =>
          ∑' z : ℕ × C.Source Y, C.coupling Y s.val z *
            (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) angle
              (vbar d Y) (L0 d K Y) k τ z.2 (r, c) : ℝ)) := by
    have hLJ : C.L Y ≤ C.J Y := by rw [h.L_eq, h.J_eq]; exact Nat.le_add_right _ _
    have hr : 0 < (r : ℕ) := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp r.property).1
    have hdiv : (r : ℕ) * roughPeriod (C.D Y) ∣ C.Q Y := by
      rw [h.Q_eq, Q]
      change (r:ℕ)*roughPeriod (C.D Y) ∣ dilationCRTModulus (multiplicativeD d padding Y)
      rw [← h.D_eq]
      exact dilation_mul_roughPeriod_dvd_modulus hr (mem_Ioc.mp r.property).2
    have hKpos : 0 < cellWindowLength angle (C.mean Y) (vbar d Y)
        (poissonCellHeight (C.mean Y)) c := by
      rw [LambertDigits.Rates.Pisot.Arithmetic.mean_eq_optimized C h]
      have hp : (0 : ℝ) < cellWindowLength angle (mu d Y) (vbar d Y) (cellH d Y) c :=
        (div_pos (Nat.cast_pos.mpr hH) (by positivity)).trans_le (hK (vbar d Y) c).1
      exact_mod_cast hp
    have hreserveBound : 4 * reserveThreshold d angle Y ≤
        ((cellWindowLength angle (C.mean Y) (vbar d Y)
          (poissonCellHeight (C.mean Y)) c : ℝ) * roughDensity (C.D Y) / 2) *
            centralPoissonConstant := by
      rw [LambertDigits.Rates.Pisot.Arithmetic.mean_eq_optimized C h, hrho]
      apply reserveThreshold_mean_bound ha (varrho_pos d Y).le
        (Nat.cast_nonneg _) (hK (vbar d Y) c).1
      apply le_of_eq
      dsimp only [cellH]
      ring
    have hh := hcover angle (vbar d Y) (L0 d K Y) k r c
      (reserveThreshold d angle Y) (memberOutBound d 30 K Y)
      hQ hN ha (vbar_nonneg d Y) hv' hH' hLJ hdiv hKpos
      (reserveThreshold_pos d ha hH) (memberOutBound_nonneg d (by norm_num : (0 : ℝ) ≤ 30) K Y)
      hreserveBound (fun s hs j hj => hmask s hs r j (mem_filter.mp hj).2)
    simpa only [LambertDigits.Rates.Pisot.Arithmetic.mean_eq_optimized C h, hrho, cellH] using hh
  have hh := actualMeanPivotCount_lower_from_cells C Y (vbar d Y) (L0 d K Y) k ha
    (vbar_nonneg d Y) hv' hH' hD hL hQ hN (memberOutBound_nonneg d (by norm_num : (0 : ℝ) ≤ 30) K Y)
    (fun c => by simpa only [LambertDigits.Rates.Pisot.Arithmetic.mean_eq_optimized C h, cellH] using (hK (vbar d Y) c).1)
    (fun r c => by
      simpa only [LambertDigits.Rates.Pisot.Arithmetic.mean_eq_optimized C h, hrho, cellH, coverageReserve, reserveThreshold,
        LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellMean] using hcell r c)
  simpa only [hreserve] using hh

/-- `thm:rate-pisot`: one explicit mass for actual coverage and gain.
-/
def signedCoverageMassThreshold (d : MStarDataDiv a) (padding bottom angle κ : ℝ) : ℝ :=
  max (signedArithmeticMassThreshold d padding)
    (max (exp (coverageNuThreshold a bottom κ
      (paperAtomConstant angle κ (paperReserveConstant angle)))) (36*angle^2))

theorem signed_coverage_nu (d : MStarDataDiv a) (padding bottom angle κ : ℝ) (Y : ℕ)
    (hmass : signedCoverageMassThreshold d padding bottom angle κ ≤ lambda d Y) :
    coverageNuThreshold a bottom κ (paperAtomConstant angle κ (paperReserveConstant angle)) ≤ nu d Y := by
  have hE := (le_max_left _ _).trans ((le_max_right _ _).trans hmass)
  have hh := log_le_log (exp_pos _) hE
  simpa only [log_exp, nu, activeNu] using hh

theorem signed_coverage_window_height (d : MStarDataDiv a) (padding bottom κ : ℝ)
    {angle : ℝ} (ha : 0 < angle) (Y : ℕ)
    (hmass : signedCoverageMassThreshold d padding bottom angle κ ≤ lambda d Y) :
    2*angle ≤ (cellH d Y:ℝ) := by
  have hs : signedArithmeticMassThreshold d padding ≤ lambda d Y := (le_max_left _ _).trans hmass
  have har := signed_arithmetic_old_tests d padding Y hs
  have hn : 36*angle^2 ≤ lambda d Y := (le_max_right _ _).trans ((le_max_right _ _).trans hmass)
  have hroot : 6*angle ≤ sqrt (lambda d Y) := by
    apply (le_sqrt (by positivity) (d.activeScale_pos (Y:ℝ)).le).mpr
    nlinarith
  have hH := (cell_height_bounds d 2 Y har).1
  linarith

/-- `thm:rate-pisot`: the actual global coverage, uniformly above the explicit mass.
-/
theorem signed_global_coverage_of_mass (d : MStarDataDiv a) {padding bottom β κ : ℝ}
    (hp : 0 ≤ padding) (hb : 0 < bottom) (hβ : 1 < β) (Y : ℕ)
    (hmass : signedCoverageMassThreshold d padding bottom (LambertDigits.Normality.Divergence.Pisot.multiplicativeAngle a β) κ ≤ lambda d Y) :
    let C := multiplicativePivotData d padding bottom β κ
    ∀ k:ℕ, coverageCountLower C Y (LambertDigits.Normality.Divergence.Pisot.multiplicativeAngle a β) (L0 d bottom Y) k
      (memberOutBound d 30 bottom Y) ≤
      C.actualMeanPivotCount Y (LambertDigits.Normality.Divergence.Pisot.multiplicativeAngle a β) (vbar d Y)
        (L0 d bottom Y) k (reserveThreshold d (LambertDigits.Normality.Divergence.Pisot.multiplicativeAngle a β) Y) *
          (k+L0 d bottom Y:ℕ) / ((Fintype.card (C.Dilation Y):ℝ)*C.L Y) := by
  let C := multiplicativePivotData d padding bottom β κ
  have h := multiplicative_pivot_data_parameter d padding bottom β κ
  have hs : signedArithmeticMassThreshold d padding ≤ lambda d Y := (le_max_left _ _).trans hmass
  have har := signed_arithmetic_old_tests d padding Y hs
  obtain ⟨_, _, hμ, hv⟩ := intensity_center_bounds d 2 Y har
  have hangle := LambertDigits.Normality.Divergence.Pisot.multiplicative_angle_pos d hβ
  exact signed_global_coverage_at C h hangle Y bottom hμ
    (signed_coverage_window_height d padding bottom κ hangle Y hmass)
    (two_modulus_le_sample d 2 Y har) hv
    (signed_member_loss_of_mass d hp _ _ hb Y hs)

/-- `thm:rate-pisot`: the actual atom parameter lies strictly between zero and one.
-/
theorem signed_theta_range_of_mass (d : MStarDataDiv a) {padding bottom β κ : ℝ}
    (hb : 0 < bottom) (hβ : 1 < β) (hk : 0 < κ) (Y : ℕ)
    (hmass : signedCoverageMassThreshold d padding bottom (LambertDigits.Normality.Divergence.Pisot.multiplicativeAngle a β) κ ≤ lambda d Y) :
    0 < multiplicativeTheta d padding bottom β κ Y ∧ multiplicativeTheta d padding bottom β κ Y < 1 := by
  have hs : signedArithmeticMassThreshold d padding ≤ lambda d Y := (le_max_left _ _).trans hmass
  have har := signed_arithmetic_old_tests d padding Y hs
  obtain ⟨hHlo,hHhi,_⟩ := cell_height_bounds d 2 Y har
  have ha := LambertDigits.Normality.Divergence.Pisot.multiplicative_angle_pos d hβ
  have hC := paperAtomConstant_pos (κ:=κ) ha (paperReserveConstant_pos ha)
  exact (coverage_gain_of_nu d hb.le hk hC Y
    (signed_coverage_nu d padding bottom _ κ Y hmass) hHlo hHhi).2.2.2

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.signed_global_coverage_at
#print axioms LambertDigits.Pisot.Rates.signed_coverage_nu
#print axioms LambertDigits.Pisot.Rates.signed_coverage_window_height
#print axioms LambertDigits.Pisot.Rates.signed_global_coverage_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_theta_range_of_mass
