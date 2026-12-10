import LambertDigits.Profiles.Adaptive.AdaptivePrimeWindow
import LambertDigits.Profiles.Adaptive.AdaptiveRates

/-! # The Poisson-mean spread and the full adaptive interval cap -/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto)

/-- Paper: prop:positive (Proposition F.32), A=sqrt(mu) min(s₀,1).
-/
def effectiveSpread (μ : ℝ → ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  sqrt (μ Y)*min (initialSlope s Y) 1

/-- Paper: prop:positive (Proposition F.32), the actual central spread.
-/
theorem meanTendstoOfRatio {μ : ℝ → ℝ}
    (hμ : Tendsto (fun Y => μ Y / lambda Y) atTop (𝓝 1)) :
    Tendsto μ atTop atTop := by
  have h := Filter.Tendsto.pos_mul_atTop zero_lt_one hμ lambda_tendsto
  apply h.congr'
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0] with Y hlam
  exact div_mul_cancel₀ (μ Y) hlam.ne'

/-- Paper: prop:positive (Proposition F.32), the actual central spread.
-/
theorem effectiveSpreadRatioTendsto {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s)
    {μ : ℝ → ℝ} (hμ : Tendsto (fun Y => μ Y / lambda Y) atTop (𝓝 1)) :
    Tendsto (fun Y => effectiveSpread μ s Y / availableSpread s Y) atTop (𝓝 1) := by
  have h : Tendsto (fun Y => sqrt (μ Y / lambda Y)) atTop (𝓝 1) := by
    simpa only [sqrt_one] using hμ.sqrt
  apply h.congr'
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    (availableSpreadTendsto hK hs).eventually_gt_atTop 0] with Y hlam hA0
  have hmin : min (initialSlope s Y) 1 ≠ 0 := by
    intro heq
    simp only [availableSpread, heq, mul_zero, lt_self_iff_false] at hA0
  rw [Real.sqrt_div' _ hlam.le]
  unfold effectiveSpread availableSpread
  exact (mul_div_mul_right _ _ hmin).symm

/-- Paper: prop:positive (Proposition F.32), the actual central spread.
-/
theorem effectiveSpreadTendsto {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s)
    {μ : ℝ → ℝ} (hμ : Tendsto (fun Y => μ Y / lambda Y) atTop (𝓝 1)) :
    Tendsto (effectiveSpread μ s) atTop atTop := by
  have h := Filter.Tendsto.pos_mul_atTop zero_lt_one
    (effectiveSpreadRatioTendsto hK hs hμ) (availableSpreadTendsto hK hs)
  apply h.congr'
  filter_upwards [(availableSpreadTendsto hK hs).eventually_gt_atTop 0] with Y hA0
  exact div_mul_cancel₀ (effectiveSpread μ s Y) hA0.ne'

/-- Paper: prop:positive (Proposition F.32), the actual central spread.
-/
theorem logEffectiveSpreadRatioTendsto {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s)
    {μ : ℝ → ℝ} (hμ : Tendsto (fun Y => μ Y / lambda Y) atTop (𝓝 1)) :
    Tendsto (fun Y => log (effectiveSpread μ s Y) / chi s Y) atTop (𝓝 1) := by
  have hlog : Tendsto (fun Y => log (effectiveSpread μ s Y / availableSpread s Y)) atTop (𝓝 0) := by
    simpa only [log_one, Function.comp_def] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
        (effectiveSpreadRatioTendsto hK hs hμ)
  have h := (hlog.mul (tendsto_inv_atTop_zero.comp (chiTendsto hK hs))).add_const 1
  simp only [zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [(effectiveSpreadTendsto hK hs hμ).eventually_gt_atTop 0,
    (availableSpreadTendsto hK hs).eventually_gt_atTop 0,
    (chiTendsto hK hs).eventually_gt_atTop 0] with Y hA hA0 hχ
  rw [log_div hA.ne' hA0.ne']
  change (log (effectiveSpread μ s Y) - chi s Y) * (chi s Y)⁻¹ + 1 =
    log (effectiveSpread μ s Y) / chi s Y
  field_simp [hχ.ne'] <;> ring

/-- Paper: prop:positive (Proposition F.32), log A=chi+o(1) for the
actual adaptive prime-window mean, with no slope regular-variation hypothesis.
-/
theorem actualLogSpreadDifferenceTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => log (effectiveSpread (poissonMean s) s Y)-chi s Y)
      atTop (𝓝 0) := by
  have hratio := effectiveSpreadRatioTendsto hK hs (poissonMeanDivLambdaTendsto hK hs)
  have hlog : Tendsto (fun Y => log (effectiveSpread (poissonMean s) s Y/availableSpread s Y))
      atTop (𝓝 0) := by
    simpa only [log_one,Function.comp_def] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
  apply hlog.congr'
  filter_upwards [(effectiveSpreadTendsto hK hs (poissonMeanDivLambdaTendsto hK hs)).eventually_gt_atTop 0,
    (availableSpreadTendsto hK hs).eventually_gt_atTop 0] with Y hA hA0
  exact log_div hA.ne' hA0.ne'

/-- Paper: prop:positive (Proposition F.32), the full rounded comparison
cap vanishes with A evaluated at the actual adaptive Poisson mean.
-/
theorem actualComparisonCapTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {K G Q : ℝ} (hK0 : 0 ≤ K) (hG : 0 ≤ G) (hQ : 1 ≤ Q) :
    Tendsto (fun Y => 18*(2*(comparisonSteps K s Y : ℝ)+1)*G*
      Q^(comparisonSteps K s Y)/effectiveSpread (poissonMean s) s Y) atTop (𝓝 0) := by
  have h := (comparisonCapTendsto hK hs hK0 hG hQ).div
    (effectiveSpreadRatioTendsto hK hs (poissonMeanDivLambdaTendsto hK hs)) one_ne_zero
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards [(availableSpreadTendsto hK hs).eventually_gt_atTop 0,
    (effectiveSpreadTendsto hK hs (poissonMeanDivLambdaTendsto hK hs)).eventually_gt_atTop 0]
    with Y hA0 hA
  change (18*(2*(comparisonSteps K s Y : ℝ)+1)*G*Q^(comparisonSteps K s Y)/availableSpread s Y)/
      (effectiveSpread (poissonMean s) s Y/availableSpread s Y) = _
  field_simp [hA0.ne',hA.ne']

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.effectiveSpreadRatioTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.actualLogSpreadDifferenceTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.actualComparisonCapTendsto
