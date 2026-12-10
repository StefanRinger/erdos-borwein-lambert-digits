import LambertDigits.Profiles.Adaptive.PositiveBlockGeometry
import LambertDigits.Profiles.Adaptive.AdaptiveRoughness

/-! # The real rounded number of complete adaptive blocks has full capacity -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto)

/-- Paper: prop:positive (Proposition F.32), the linear scale is
negligible compared with the literal rounded quadratic word length.
-/
theorem lambdaDivLengthTendsto :
    Tendsto (fun Y => lambda Y/(ell Y : ℝ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun Y => 1/lambda Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lambda_tendsto
  have h := hi.div LambertDigits.Arithmetic.Model.PaperParameter.ell_div_lambda_sq_tendsto (by norm_num)
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_gt_atTop 0] with Y hlam hell
  change 0 < ell Y at hell
  have he : (ell Y : ℝ) ≠ 0 := by exact_mod_cast hell.ne'
  change (1/lambda Y)/((ell Y : ℝ)/lambda Y^2)=lambda Y/(ell Y : ℝ)
  field_simp [hlam.ne',he]

/-- Paper: prop:positive (Proposition F.32), the actual logarithmic
spread is o(ell).
-/
theorem chiDivLengthTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => chi s Y/(ell Y : ℝ)) atTop (𝓝 0) := by
  have h := (chiDivLambdaTendsto hK hs).mul lambdaDivLengthTendsto
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0] with Y hlam
  exact div_mul_div_cancel₀ hlam.ne'

/-- Paper: prop:positive (Proposition F.32), the complete adaptive
pivot block width is o(ell).
-/
theorem pivotBlockWidthDivLengthTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => (pivotBlockWidth B c Γ s Y : ℝ)/(ell Y : ℝ)) atTop (𝓝 0) := by
  have h := (pivotBlockWidthDivChiTendsto hK hs hB).mul (chiDivLengthTendsto hK hs)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [(chiTendsto hK hs).eventually_gt_atTop 0] with Y hchi
  exact div_mul_div_cancel₀ hchi.ne'

/-- Paper: prop:positive (Proposition F.32), the literal block
margin is o(ell).
-/
theorem blockMarginDivLengthTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => (blockMargin s Y : ℝ)/(ell Y : ℝ)) atTop (𝓝 0) := by
  have h := (blockMarginDivChiTendsto hK hs).mul (chiDivLengthTendsto hK hs)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [(chiTendsto hK hs).eventually_gt_atTop 0] with Y hchi
  exact div_mul_div_cancel₀ hchi.ne'

/-- Paper: prop:positive (Proposition F.32), both actual boundaries
fit inside the finite word at all sufficiently large real scales.
-/
theorem pivotBoundariesFitEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, initialCutoff B Y+blockMargin s Y ≤ ell Y := by
  have hrate : Tendsto (fun Y => ((initialCutoff B Y+blockMargin s Y : ℕ) : ℝ)/ell Y)
      atTop (𝓝 0) := by
    simpa only [Nat.cast_add,add_div,add_zero] using
      (initialCutoffDivLengthTendsto hB).add (blockMarginDivLengthTendsto hK hs)
  filter_upwards [hrate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_gt_atTop 0] with Y hY he
  have heR : (0 : ℝ) < ell Y := by exact_mod_cast he
  exact_mod_cast ((div_lt_one heR).mp hY).le

/-- Paper: prop:positive (Proposition F.32), the actual whole
block count, with both boundary losses and rounding, fills asymptotically all of ell.
-/
theorem pivotBlockCapacityTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => (pivotBlockCount B c Γ s Y : ℝ)*
      (pivotBlockWidth B c Γ s Y : ℝ)/(ell Y : ℝ)) atTop (𝓝 1) := by
  have herr : Tendsto (fun Y =>
      ((initialCutoff B Y+blockMargin s Y+pivotGap B c Γ s Y+blockMargin s Y : ℕ) : ℝ)/ell Y)
      atTop (𝓝 0) := by
    simpa only [pivotBlockWidth,Nat.cast_add,add_div,add_zero,add_assoc] using
      ((initialCutoffDivLengthTendsto hB).add (blockMarginDivLengthTendsto hK hs)).add
        (pivotBlockWidthDivLengthTendsto hK hs hB)
  have hd : Tendsto (fun Y => 1-(pivotBlockCount B c Γ s Y : ℝ)*
      (pivotBlockWidth B c Γ s Y : ℝ)/(ell Y : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ herr
    · filter_upwards [pivotBoundariesFitEventually hK hs hB,
        LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_gt_atTop 0,
        (blockMarginTendsto hK hs).eventually_gt_atTop 0] with Y hH he hL
      exact (fullBlockRateBounds he (by omega) hH).1
    · filter_upwards [pivotBoundariesFitEventually hK hs hB,
        LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_gt_atTop 0,
        (blockMarginTendsto hK hs).eventually_gt_atTop 0] with Y hH he hL
      exact (fullBlockRateBounds he (by omega) hH).2
  simpa only [sub_zero,sub_sub_cancel] using hd.const_sub 1

/-- Paper: prop:positive (Proposition F.32), the actual retained
pivot gain is measured in bits, for every integer base B≥2.
-/
theorem pivotBitGainPerBlockTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => logb 2 (1/intervalCap c Γ s Y)/(pivotBlockWidth B c Γ s Y : ℝ))
      atTop (𝓝 (logb 2 (B : ℝ))) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (B : ℝ) ≠ 0 := by linarith
  have hBm1 : (B : ℝ) ≠ -1 := by linarith
  have h := (pivotGainPerBlockTendsto hK hs hB).const_mul (logb 2 (B : ℝ))
  simp only [mul_one] at h
  apply h.congr
  intro Y
  rw [← mul_div_assoc,mul_logb hB0 hB1.ne' hBm1]

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.pivotBlockCapacityTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.pivotBitGainPerBlockTendsto
