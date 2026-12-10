import LambertDigits.Profiles.Adaptive.AdaptiveRoughness
import LambertDigits.Profiles.Adaptive.PositiveDivisorRate

/-! # The steep remainder budget at the literal fourth-root dilation scale -/

noncomputable section
open Filter Real
open scoped Classical Topology

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), steep scales force
chi≥nu/4 even after capping the initial slope by one.
-/
theorem chiGeQuarterNuOnSteep (s : ℕ → ℝ) (Y : ℝ)
    (hlam : 1 ≤ lambda Y) (hsteep : (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y) :
    nu Y/4 ≤ chi s Y := by
  have hlam0 : 0 < lambda Y := by linarith
  have hcap : (lambda Y)^(-1/4 : ℝ) ≤ min (initialSlope s Y) 1 :=
    le_min hsteep (rpow_le_one_of_one_le_of_nonpos hlam (by norm_num))
  have hA : (lambda Y)^(1/4 : ℝ) ≤ availableSpread s Y := by
    calc
      _ = sqrt (lambda Y)*(lambda Y)^(-1/4 : ℝ) := by
        rw [sqrt_eq_rpow,← rpow_add hlam0]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hcap (sqrt_nonneg _)
  have hlog := log_le_log (rpow_pos_of_pos hlam0 (1/4 : ℝ)) hA
  rw [log_rpow hlam0] at hlog
  change log (lambda Y)/4 ≤ log (availableSpread s Y)
  linarith

/-- Paper: prop:positive (Proposition F.32), rounding D down
retains at least half the fourth-root logarithmic scale.
-/
theorem logDilationLower (s : ℕ → ℝ) (Y : ℝ) (hu : 16 ≤ radius s Y) :
    sqrt (radius s Y)/2 ≤ log (dilation s Y : ℝ) := by
  have hu0 : 0 ≤ radius s Y := by linarith
  have hroot4 : 4 ≤ sqrt (radius s Y) := by
    nlinarith [sqrt_nonneg (radius s Y),sq_sqrt hu0]
  have hexp : 2 ≤ exp (sqrt (radius s Y)) := by
    nlinarith [add_one_le_exp (sqrt (radius s Y))]
  have hfloor := Nat.lt_floor_add_one (exp (sqrt (radius s Y)))
  change exp (sqrt (radius s Y)) < (dilation s Y : ℝ)+1 at hfloor
  have hhalf : exp (sqrt (radius s Y))/2 ≤ (dilation s Y : ℝ) := by linarith
  have hlog := log_le_log (by positivity : 0 < exp (sqrt (radius s Y))/2) hhalf
  rw [log_div (exp_ne_zero _) (by norm_num : (2 : ℝ) ≠ 0),log_exp] at hlog
  have hlog2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- Paper: prop:positive (Proposition F.32), the actual double
logarithm of D is eventually nonnegative.
-/
theorem logLogDilationNonneg (s : ℕ → ℝ) (Y : ℝ) (hu : 16 ≤ radius s Y) :
    0 ≤ log (log (dilation s Y : ℝ)) := by
  have hroot4 : 4 ≤ sqrt (radius s Y) := by
    nlinarith [sqrt_nonneg (radius s Y),sq_sqrt (show 0 ≤ radius s Y by linarith)]
  exact log_nonneg (by linarith [logDilationLower s Y hu])

/-- Paper: prop:positive (Proposition F.32), the new fourth-root
dilation still controls the entire log(nu) entropy cost on steep scales.
-/
theorem steepLogNuBudget (s : ℕ → ℝ) (Y : ℝ)
    (hnu : 1 ≤ nu Y) (hchi : 0 < chi s Y) (hu : 16 ≤ radius s Y)
    (hnuChi : nu Y/4 ≤ chi s Y) :
    1+log (nu Y) ≤ 8*(1+log (log (dilation s Y : ℝ))) := by
  have hnu0 : 0 < nu Y := by linarith
  have hu0 : 0 < radius s Y := by linarith
  have hD := logDilationLower s Y hu
  have hlogChi : log (chi s Y) ≤ 4*log (log (dilation s Y : ℝ))+4*log 2 := by
    have h := log_le_log (by positivity : 0 < sqrt (radius s Y)/2) hD
    rw [log_div (sqrt_pos.mpr hu0).ne' (by norm_num : (2 : ℝ) ≠ 0),
      log_sqrt hu0.le] at h
    have hlogRadius : log (radius s Y) = log (chi s Y)/2 := log_sqrt hchi.le
    rw [hlogRadius] at h
    linarith
  have hlogNu : log (nu Y) ≤ log 4+log (chi s Y) := by
    have h := log_le_log hnu0 (show nu Y ≤ 4*chi s Y by linarith)
    simpa only [log_mul (by norm_num : (4 : ℝ) ≠ 0) hchi.ne'] using h
  have htwo := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hfour := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have hnonneg := logLogDilationNonneg s Y hu
  linarith

/-- Paper: prop:positive (Proposition F.32), a global rate that is
zero off the steep branch; alternating scale types remain allowed.
-/
def steepMaskBudget (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  if (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y then
    LambertDigits.Arithmetic.Model.divisorDensity (dilation s Y)*(1+log (nu Y)) else 0

/-- Paper: prop:positive (Proposition F.32), the complete steep
divisor-mask entropy factor vanishes at the new adaptive dilation.
-/
theorem steepMaskBudgetTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (steepMaskBudget s) atTop (𝓝 0) := by
  have hmajor := (divisorDensityLogBudgetTendsto.comp (dilationTendsto hK hs)).const_mul 8
  simp only [Function.comp_def,mul_zero] at hmajor
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [nu_tendsto.eventually_ge_atTop 1] with Y hnu
    unfold steepMaskBudget
    split_ifs
    · exact mul_nonneg (LambertDigits.Arithmetic.Model.divisor_density_nonneg _)
        (by linarith [log_nonneg hnu])
    · exact le_rfl
  · filter_upwards [nu_tendsto.eventually_ge_atTop 1,
      lambda_tendsto.eventually_ge_atTop 1,(chiTendsto hK hs).eventually_gt_atTop 0,
      (radiusTendsto hK hs).eventually_ge_atTop 16] with Y hnu hlam hchi hu
    unfold steepMaskBudget
    split_ifs with hsteep
    · have h := mul_le_mul_of_nonneg_left
        (steepLogNuBudget s Y hnu hchi hu (chiGeQuarterNuOnSteep s Y hlam hsteep))
        (LambertDigits.Arithmetic.Model.divisor_density_nonneg (dilation s Y))
      simpa only [mul_assoc,mul_left_comm] using h
    · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
        (mul_nonneg (LambertDigits.Arithmetic.Model.divisor_density_nonneg _)
          (by linarith [logLogDilationNonneg s Y hu]))

/-- Paper: prop:positive (Proposition F.32), the companion
prime-power/excess coding cost also vanishes at the chosen D.
-/
theorem inverseLogDilationTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => 1/log (dilation s Y : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (dilationTendsto hK hs)))

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.steepMaskBudgetTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.inverseLogDilationTendsto
