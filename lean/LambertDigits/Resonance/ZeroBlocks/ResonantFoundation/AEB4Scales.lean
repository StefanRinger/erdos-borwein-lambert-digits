import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PrimeWindowScale
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AHeightScale
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AFarBadDecay
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ResonantConstants

/-! # Concrete scales and the actual height/far-tail errors for EB4 -/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant.EB4

noncomputable def shiftWindow (N : ℕ) : ℕ := linearLogarithmicWindow 100 N
noncomputable def middleCutoff (N : ℕ) : ℕ := primeWindowCutoff 1769472 N
noncomputable def productCutoff (N : ℕ) : ℝ := coreProductCutoff (1 / 9216) N
noncomputable def rankinTilt (N : ℕ) : ℝ := Real.log 192 / Real.log (middleCutoff N)

theorem shiftWindow_linear :
    ∀ᶠ N in atTop, (shiftWindow N : ℝ) ≤ 102 * farTailLogScale N := by
  simpa only [shiftWindow, show (100 : ℝ) + 2 = 102 by norm_num] using
    linearLogarithmicWindow_linear_eventually (by norm_num : (0 : ℝ) ≤ 100)

theorem modulus_geometry_eventually :
    ∀ᶠ N in atTop, 2 * cubicPrimeModulus N ≤ N ∧
      shiftWindow N ≤ cubicSmallCutoff N ∧ cubicSmallCutoff N ≤ middleCutoff N ∧ shiftWindow N ≤ N :=
  linearLogarithmicWindow_modulus_geometry_eventually (by norm_num : (0 : ℝ) ≤ 100)
    (by norm_num : (0 : ℝ) < 1769472)

theorem divisor_profile_power_majorant (v : ℕ) : v + 1 ≤ 2 ^ v := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    rw [pow_succ]
    omega

theorem quarter_height_bad_tendsto_zero :
    Tendsto (fun N => (((range (cubicPrimeModulus N)).filter (fun a =>
      ¬aHeightGood (fun v => v + 1) (fun _ => linearSmallCap N) 2 (cubicSmallCutoff N)
        (shiftWindow N) (quarterHeightCap (farTailLogScale N)) a)).card : ℝ) /
          cubicPrimeModulus N) atTop (𝓝 0) := by
  obtain ⟨s, hs, hsmall⟩ := exists_small_height_scale 1
  exact aHeightGood_bad_mass_tendsto_zero (fun v => v + 1) 2 1 (by norm_num)
    (fun v hv => by simpa only [one_mul] using divisor_profile_power_majorant v) hs hsmall
    cubicSmallCutoff cubicPrimeModulus shiftWindow (fun N _ => linearSmallCap N) farTailLogScale
    farTailLogScale_tendsto_atTop cubicPrimeModulus_pos cubicPrimeModulus_spec 102 shiftWindow_linear

theorem sqrt_two_le_three_halves : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩

theorem far_bad_tendsto_zero :
    Tendsto (fun N => aFarBadMass (fun v => v + 1) 2 2 512 N (shiftWindow N)) atTop (𝓝 0) := by
  have hgrowth : ∀ v, 2 ≤ v → ((v + 1 : ℕ) : ℝ) ≤ (1 : ℝ) * (2 : ℝ) ^ v := by
    intro v hv
    simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (show ((v + 1 : ℕ) : ℝ) ≤ ((2 ^ v : ℕ) : ℝ) by exact_mod_cast divisor_profile_power_majorant v)
  apply aFarBadMass_tendsto_zero (fun v => v + 1) (by rfl) 2 2 512
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
    (sqrt_two_le_three_halves.trans (by norm_num)) sqrt_two_le_three_halves hgrowth shiftWindow
  apply Eventually.of_forall
  intro N
  have hroot : ((2 ^ 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    norm_num
  rw [hroot]
  apply logarithmicTailCutoff_le_linearLogarithmicWindow
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  linarith [log_two_bounds.1]

end LambertDigits.Digits.Foundation.Resonant.EB4
