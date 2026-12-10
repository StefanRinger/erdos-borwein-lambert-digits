import LambertDigits.Profiles.Adaptive.PositiveAsymptotics

/-! # The complete logarithmic pivot costs relative to chi -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive

/-- Paper: prop:positive (Proposition F.32), every fixed rounded
O(u+1) chain has length o(chi).
-/
theorem comparisonStepsDivChiTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {K : ℝ} (hK0 : 0 ≤ K) :
    Tendsto (fun Y => (comparisonSteps K s Y : ℝ)/chi s Y) atTop (𝓝 0) := by
  have h := ((radiusDivChiTendsto hK hs).add
    (tendsto_inv_atTop_zero.comp (chiTendsto hK hs))).const_mul K
  simp only [add_zero,mul_zero] at h
  apply naturalCeilRate (chiTendsto hK hs) _
    (Eventually.of_forall fun Y => mul_nonneg hK0 (by unfold radius; positivity))
  convert h using 1
  funext Y
  simp only [Function.comp_def]
  ring

/-- Paper: prop:positive (Proposition F.32), the actual comparison
factor contributes only o(chi) to the logarithmic pivot gap.
-/
theorem logComparisonFactorDivChiTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => log (comparisonFactor c Γ s Y)/chi s Y) atTop (𝓝 0) := by
  have hΓ : 0 < Γ := zero_lt_one.trans_le hK.gammaGeOne
  have hQ : 0 < 2*Γ^2 := by positivity
  have h1 := (tendsto_inv_atTop_zero.comp (chiTendsto hK hs)).const_mul (log Γ)
  have h2 := (comparisonStepsDivChiTendsto hK hs (K := 12/c) (div_nonneg (by norm_num) hK.widthPos.le)).mul_const (log (2*Γ^2))
  have h := h1.add h2
  simp only [mul_zero,zero_mul,add_zero] at h
  apply h.congr
  intro Y
  unfold comparisonFactor
  rw [log_mul hΓ.ne' (pow_ne_zero _ hQ.ne'),log_pow]
  simp only [Function.comp_def]
  ring

/-- Paper: prop:positive (Proposition F.32), log(u)=o(chi) at the
literal radius u=sqrt(chi).
-/
theorem logRadiusDivChiTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => log (radius s Y)/chi s Y) atTop (𝓝 0) := by
  have hlog : Tendsto (fun Y => log (radius s Y)/radius s Y) atTop (𝓝 0) :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp (radiusTendsto hK hs)
  have h := hlog.mul (radiusDivChiTendsto hK hs)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [(radiusTendsto hK hs).eventually_gt_atTop 0] with Y hu
  exact div_mul_div_cancel₀ hu.ne'

/-- Paper: prop:positive (Proposition F.32), the full additive
comparison error also has logarithm o(chi).
-/
theorem logComparisonErrorDivChiTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => log (comparisonError c s Y)/chi s Y) atTop (𝓝 0) := by
  have hmajor : Tendsto (fun Y => comparisonError c s Y/chi s Y) atTop (𝓝 0) := by
    have h := ((comparisonStepsDivChiTendsto hK hs (K := 12/c) (div_nonneg (by norm_num) hK.widthPos.le)).const_mul 2).add
      (tendsto_inv_atTop_zero.comp (chiTendsto hK hs))
    simp only [mul_zero,add_zero] at h
    simpa only [comparisonError,add_div,mul_div_assoc,one_div,Function.comp_def] using h
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [(chiTendsto hK hs).eventually_ge_atTop 0] with Y hchi
    have he : 1 ≤ comparisonError c s Y := by
      unfold comparisonError
      have h := Nat.cast_nonneg (α := ℝ) (comparisonSteps (12/c) s Y)
      linarith
    exact div_nonneg (log_nonneg he) hchi
  · filter_upwards [(chiTendsto hK hs).eventually_ge_atTop 0] with Y hchi
    exact div_le_div_of_nonneg_right (log_le_self (by unfold comparisonError; positivity)) hchi

/-- Paper: prop:positive (Proposition F.32), the actual gap's
full logarithm is chi+o(chi), including F, u, and the shifted mean spread A.
-/
theorem logGapScaleDivChiTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => log (comparisonFactor c Γ s Y*radius s Y*
      effectiveSpread (poissonMean s) s Y)/chi s Y) atTop (𝓝 1) := by
  have h := ((logComparisonFactorDivChiTendsto hK hs).add (logRadiusDivChiTendsto hK hs)).add
    (logEffectiveSpreadRatioTendsto hK hs (poissonMeanDivLambdaTendsto hK hs))
  simp only [add_zero,zero_add] at h
  apply h.congr'
  filter_upwards [(radiusTendsto hK hs).eventually_gt_atTop 0,
    (effectiveSpreadTendsto hK hs (poissonMeanDivLambdaTendsto hK hs)).eventually_gt_atTop 0]
    with Y hu hA
  have hF : 0 < comparisonFactor c Γ s Y :=
    zero_lt_one.trans_le (comparisonFactorGeOne hK.gammaGeOne c s Y)
  rw [log_mul (mul_ne_zero hF.ne' hu.ne') hA.ne',log_mul hF.ne' hu.ne']
  ring

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.logGapScaleDivChiTendsto
