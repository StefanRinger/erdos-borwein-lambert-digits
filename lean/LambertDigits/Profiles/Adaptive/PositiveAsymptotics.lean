import LambertDigits.Profiles.Adaptive.PositivePivotParameters
import LambertDigits.Profiles.Adaptive.AdaptiveField

/-! # Exact rounded rates for the adaptive profile parameters -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto)

/-- Paper: prop:positive (Proposition F.32), rounding an eventually
nonnegative numerator does not change a rate with divergent denominator.
-/
theorem naturalCeilRate {f g : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto g atTop atTop)
    (hf : Tendsto (fun Y => f Y/g Y) atTop (𝓝 a))
    (hf0 : ∀ᶠ Y in atTop, 0 ≤ f Y) :
    Tendsto (fun Y => (⌈f Y⌉₊ : ℝ)/g Y) atTop (𝓝 a) := by
  have herr : Tendsto (fun Y => ((⌈f Y⌉₊ : ℝ)-f Y)/g Y) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp hg)
    · filter_upwards [hg.eventually_gt_atTop 0] with Y hY
      exact div_nonneg (sub_nonneg.mpr (Nat.le_ceil _)) hY.le
    · filter_upwards [hg.eventually_gt_atTop 0,hf0] with Y hY hfY
      have hc := Nat.ceil_lt_add_one hfY
      have he : (⌈f Y⌉₊ : ℝ)-f Y ≤ 1 := by linarith
      simpa only [one_div,Function.comp_def] using div_le_div_of_nonneg_right he hY.le
  have h := herr.add hf
  simp only [zero_add] at h
  exact h.congr' (Eventually.of_forall fun Y => by ring)

/-- Paper: prop:positive (Proposition F.32), u=sqrt(chi) is
negligible compared with chi.
-/
theorem radiusDivChiTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => radius s Y/chi s Y) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp (radiusTendsto hK hs)
  apply h.congr'
  filter_upwards [(chiTendsto hK hs).eventually_gt_atTop 0] with Y hchi
  have hu : 0 < radius s Y := sqrt_pos.mpr hchi
  have hsq : (radius s Y)^2 = chi s Y := sq_sqrt hchi.le
  calc
    (radius s Y)⁻¹ = radius s Y/(radius s Y)^2 := by field_simp <;> ring
    _ = radius s Y/chi s Y := by rw [hsq]

/-- Paper: prop:positive (Proposition F.32), the actual rounded
margin ceil(u^(9/10)) is o(chi).
-/
theorem blockMarginDivChiTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => (blockMargin s Y : ℝ)/chi s Y) atTop (𝓝 0) := by
  apply naturalCeilRate (chiTendsto hK hs) _
    (Eventually.of_forall fun Y => rpow_nonneg (sqrt_nonneg _) _)
  apply squeeze_zero' _ _ (radiusDivChiTendsto hK hs)
  · filter_upwards [(chiTendsto hK hs).eventually_ge_atTop 0] with Y hchi
    exact div_nonneg (rpow_nonneg (sqrt_nonneg _) _) hchi
  · filter_upwards [(chiTendsto hK hs).eventually_ge_atTop 0,
      (radiusTendsto hK hs).eventually_ge_atTop 1] with Y hchi hu
    exact div_le_div_of_nonneg_right (rpow_le_self_of_one_le hu (by norm_num)) hchi

/-- Paper: prop:positive (Proposition F.32), chi is negligible
compared with the original lambda scale.
-/
theorem chiDivLambdaTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => chi s Y/lambda Y) atTop (𝓝 0) := by
  have hlim : Tendsto (fun Y => nu Y/2/lambda Y) atTop (𝓝 0) := by
    have h := LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto.div_const 2
    simp only [zero_div] at h
    exact h.congr (fun Y => by ring)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [(chiTendsto hK hs).eventually_ge_atTop 0,
      lambda_tendsto.eventually_ge_atTop 0] with Y hchi hlam
    exact div_nonneg hchi hlam
  · filter_upwards [chiLeHalfNu hK hs,lambda_tendsto.eventually_ge_atTop 0]
      with Y hchi hlam
    exact div_le_div_of_nonneg_right hchi hlam

/-- Paper: prop:positive (Proposition F.32), the literal block
margin is also o(lambda).
-/
theorem blockMarginDivLambdaTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => (blockMargin s Y : ℝ)/lambda Y) atTop (𝓝 0) := by
  have h := (blockMarginDivChiTendsto hK hs).mul (chiDivLambdaTendsto hK hs)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [(chiTendsto hK hs).eventually_gt_atTop 0] with Y hchi
  exact div_mul_div_cancel₀ hchi.ne'

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.blockMarginDivChiTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.blockMarginDivLambdaTendsto
