import LambertDigits.Profiles.Adaptive.AdaptiveParameters
import LambertDigits.Digits.Foundation.Vendored.Prime.MertensSecond

/-! # Rough candidate sites at the adaptive scale

The existing reciprocal-prime limit and summable Euler-product correction
give a positive product constant. Its numerical identification is unnecessary.
The literal u^(9/10) candidate length dominates log D ≤ sqrt u.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive.Adaptive
open PrimeGapNormality.Prime

/-- Paper: prop:positive (Proposition F.32), the actual finite roughness product.
-/
def roughDensity (s : ℕ → ℝ) (Y : ℝ) : ℝ := eulerProdNat (dilation s Y)

/-- Paper: prop:positive (Proposition F.32), the finite Euler product
times log D converges to a positive constant, using the existing Mertens-II
limit and the already summable prime-power correction.
-/
theorem roughProductLogLimit :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun n : ℕ => eulerProdNat n * log (n : ℝ)) atTop (𝓝 C) := by
  obtain ⟨B,hB⟩ := exists_tendsto_mertensPrimeReciprocalSum_sub_log_log
  refine ⟨exp (-B - mertensPrimeCorrectionConstant), exp_pos _, ?_⟩
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    (hB.neg.sub tendsto_mertensPrimeCorrectionSum)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact (eulerProdNat_mul_log_eq_mertens_exp hn).symm

/-- Paper: prop:positive (Proposition F.32), the rounded adaptive dilation
has logarithm at most sqrt(u).
-/
theorem logDilationLeSqrtRadius (s : ℕ → ℝ) (Y : ℝ) :
    log (dilation s Y : ℝ) ≤ sqrt (radius s Y) := by
  have hD : (0 : ℝ) < dilation s Y := by exact_mod_cast dilationPos s Y
  have h := log_le_log hD (Nat.floor_le (exp_pos (sqrt (radius s Y))).le)
  simpa only [log_exp] using h

/-- Paper: prop:positive (Proposition F.32), the actual expected number
L₀ rho(D) of rough candidate sites diverges.
-/
theorem blockMarginRoughDensityTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => (blockMargin s Y : ℝ) * roughDensity s Y) atTop atTop := by
  obtain ⟨C,hC,hlim⟩ := roughProductLogLimit
  have hprod := (hlim.comp (dilationTendsto hK hs)).eventually
    (le_mem_nhds (show C / 2 < C by linarith))
  have hpower : Tendsto (fun Y => (C / 2) * (radius s Y) ^ (2 / 5 : ℝ))
      atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
      (radiusTendsto hK hs)).const_mul_atTop (by linarith)
  apply tendsto_atTop_mono' atTop ?_ hpower
  filter_upwards [hprod, (radiusTendsto hK hs).eventually_gt_atTop 0]
    with Y hprod hu
  have hrho : 0 < roughDensity s Y := eulerProdNat_pos _
  have hroot : 0 < sqrt (radius s Y) := sqrt_pos.mpr hu
  have hlower : C / 2 ≤ roughDensity s Y * sqrt (radius s Y) := by
    exact hprod.trans (mul_le_mul_of_nonneg_left (logDilationLeSqrtRadius s Y) hrho.le)
  have hrholower : (C / 2) / sqrt (radius s Y) ≤ roughDensity s Y :=
    (div_le_iff₀ hroot).mpr hlower
  have hceil : (radius s Y) ^ (9 / 10 : ℝ) ≤ (blockMargin s Y : ℝ) :=
    Nat.le_ceil _
  calc
    (C / 2) * (radius s Y) ^ (2 / 5 : ℝ) =
        (radius s Y) ^ (9 / 10 : ℝ) * ((C / 2) / sqrt (radius s Y)) := by
      rw [sqrt_eq_rpow]
      have hp : (radius s Y) ^ (2 / 5 : ℝ) =
          (radius s Y) ^ (9 / 10 : ℝ) / (radius s Y) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_sub hu]
        norm_num
      rw [hp]
      ring
    _ ≤ (radius s Y) ^ (9 / 10 : ℝ) * roughDensity s Y :=
      mul_le_mul_of_nonneg_left hrholower (rpow_nonneg hu.le _)
    _ ≤ (blockMargin s Y : ℝ) * roughDensity s Y :=
      mul_le_mul_of_nonneg_right hceil hrho.le

/-- Paper: prop:positive (Proposition F.32), the reciprocal coverage loss vanishes.
-/
theorem emptyCandidateBoundTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => 1 / ((blockMargin s Y : ℝ) * roughDensity s Y))
      atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (blockMarginRoughDensityTendsto hK hs)

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.roughProductLogLimit
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.blockMarginRoughDensityTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.emptyCandidateBoundTendsto
