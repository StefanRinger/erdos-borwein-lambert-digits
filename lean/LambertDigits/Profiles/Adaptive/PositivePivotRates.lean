import LambertDigits.Profiles.Adaptive.PositiveLogRates

/-! # Exact gain per literal adaptive pivot block -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive

/-- Paper: prop:positive (Proposition F.32), the actual full block
width uses the new rounded gap and the literal margin.
-/
def pivotBlockWidth (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℕ :=
  pivotGap B c Γ s Y+blockMargin s Y

/-- Paper: prop:positive (Proposition F.32), the full FuA gap
logarithm has the expected base-B rate.
-/
theorem logGapBaseDivChiTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) (B : ℕ) :
    Tendsto (fun Y => logb (B : ℝ) (comparisonFactor c Γ s Y*radius s Y*
      effectiveSpread (poissonMean s) s Y)/chi s Y) atTop (𝓝 (1/log (B : ℝ))) := by
  have h := (logGapScaleDivChiTendsto hK hs).div_const (log (B : ℝ))
  apply h.congr
  intro Y
  unfold logb
  ring

/-- Paper: prop:positive (Proposition F.32), the actual rounded
gap is log_B A+o(log A), with the fixed reserve included.
-/
theorem pivotGapDivChiTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => (pivotGap B c Γ s Y : ℝ)/chi s Y) atTop (𝓝 (1/log (B : ℝ))) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hceil : Tendsto (fun Y =>
      (⌈logb (B : ℝ) (comparisonFactor c Γ s Y*radius s Y*
        effectiveSpread (poissonMean s) s Y)⌉₊ : ℝ)/chi s Y)
      atTop (𝓝 (1/log (B : ℝ))) := by
    apply naturalCeilRate (chiTendsto hK hs) (logGapBaseDivChiTendsto hK hs B)
    filter_upwards [(radiusTendsto hK hs).eventually_ge_atTop 1,
      (effectiveSpreadTendsto hK hs (poissonMeanDivLambdaTendsto hK hs)).eventually_ge_atTop 1]
        with Y hu hA
    have hF := comparisonFactorGeOne hK.gammaGeOne c s Y
    have hFu : 1 ≤ comparisonFactor c Γ s Y*radius s Y := hu.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hF (show 0 ≤ radius s Y by linarith))
    have hFuA : 1 ≤ comparisonFactor c Γ s Y*radius s Y*effectiveSpread (poissonMean s) s Y :=
      hA.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hFu (show
        0 ≤ effectiveSpread (poissonMean s) s Y by linarith))
    exact logb_nonneg hB1 hFuA
  have h := (hceil.add (blockMarginDivChiTendsto hK hs)).add
    ((tendsto_inv_atTop_zero.comp (chiTendsto hK hs)).const_mul (6 : ℝ))
  simp only [add_zero,mul_zero] at h
  simpa only [pivotGap,Nat.cast_add,Nat.cast_ofNat,add_div,div_eq_mul_inv,Function.comp_def,add_mul] using h

/-- Paper: prop:positive (Proposition F.32), the complete block
width is asymptotic to log_B A.
-/
theorem pivotBlockWidthDivChiTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => (pivotBlockWidth B c Γ s Y : ℝ)/chi s Y)
      atTop (𝓝 (1/log (B : ℝ))) := by
  simpa only [pivotBlockWidth,Nat.cast_add,add_div,add_zero] using
    (pivotGapDivChiTendsto hK hs hB).add (blockMarginDivChiTendsto hK hs)

/-- Paper: prop:positive (Proposition F.32), the full interval-cap
gain pays the same logarithmic rate, including log(e_r) and log(F).
-/
theorem pivotGainDivChiTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) (B : ℕ) :
    Tendsto (fun Y => logb (B : ℝ) (1/intervalCap c Γ s Y)/chi s Y)
      atTop (𝓝 (1/log (B : ℝ))) := by
  have h18 := (tendsto_inv_atTop_zero.comp (chiTendsto hK hs)).const_mul (log 18)
  simp only [mul_zero] at h18
  have h := (((logEffectiveSpreadRatioTendsto hK hs (poissonMeanDivLambdaTendsto hK hs)).sub h18).sub
    (logComparisonErrorDivChiTendsto hK hs)).sub (logComparisonFactorDivChiTendsto hK hs)
  simp only [sub_zero] at h
  have hbase := h.div_const (log (B : ℝ))
  apply hbase.congr'
  filter_upwards [(effectiveSpreadTendsto hK hs (poissonMeanDivLambdaTendsto hK hs)).eventually_gt_atTop 0]
    with Y hA
  have hF : 0 < comparisonFactor c Γ s Y :=
    zero_lt_one.trans_le (comparisonFactorGeOne hK.gammaGeOne c s Y)
  have he : 0 < comparisonError c s Y := by unfold comparisonError; positivity
  rw [intervalCap,one_div_div,logb,log_div hA.ne' (by positivity),
    log_mul (by positivity : (18 : ℝ)*comparisonError c s Y ≠ 0) hF.ne',
    log_mul (by norm_num : (18 : ℝ) ≠ 0) he.ne']
  simp only [Function.comp_def]
  ring

/-- Paper: prop:positive (Proposition F.32), the actual logarithmic
gain per complete adaptive pivot block tends to one.
-/
theorem pivotGainPerBlockTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => logb (B : ℝ) (1/intervalCap c Γ s Y)/
      (pivotBlockWidth B c Γ s Y : ℝ)) atTop (𝓝 1) := by
  have hlog := baseLogPositive hB
  have hc : (1/log (B : ℝ) : ℝ) ≠ 0 := by positivity
  have h := (pivotGainDivChiTendsto hK hs B).div (pivotBlockWidthDivChiTendsto hK hs hB) hc
  rw [div_self hc] at h
  apply h.congr'
  filter_upwards [(chiTendsto hK hs).eventually_gt_atTop 0] with Y hchi
  exact div_div_div_cancel_right₀ hchi.ne' _ _

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.pivotGainPerBlockTendsto
