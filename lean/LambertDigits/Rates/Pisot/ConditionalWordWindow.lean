import LambertDigits.Rates.Pisot.ConditionalWords
import LambertDigits.Rates.Pisot.DigitFiberBudget
import LambertDigits.Rates.Parry.SampleVariation

/-! # The finite Pisot word bound on the actual nearby dilation window -/
noncomputable section
open Finset Set Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Probability LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Rates.Parry
open scoped Classical
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {β : ℝ}

theorem gapped_block_count_pos {ell r g : ℕ} (hr : 0<r) (hfit : 2*(r+g)≤ell) :
    0<ell/(r+g) := Nat.div_pos (by omega) (by omega)

theorem gapped_block_fits {ell r g : ℕ} (i : Fin (ell/(r+g))) :
    i.val*(r+g)+r≤ell := by
  have hh := Nat.mul_le_mul_right (r+g) (show i.val+1≤ell/(r+g) by omega)
  have hd := Nat.div_mul_le_self ell (r+g)
  nlinarith

theorem gapped_block_count_reciprocal {ell r g : ℕ}
    (hr : 0<r) (hfit : 2*(r+g)≤ell) :
    1/(ell/(r+g):ℕ)≤2*((r:ℝ)+g)/(ell:ℝ) := by
  have hn := gapped_block_count_pos hr hfit
  have hell : (0:ℝ)<ell := by exact_mod_cast (show 0<ell by omega)
  have hnR : (0:ℝ)<(ell/(r+g):ℕ) := Nat.cast_pos.mpr hn
  have hdiv : ell<(ell/(r+g)+1)*(r+g) := by
    simpa only [Nat.mul_comm] using Nat.lt_mul_div_succ ell (by omega : 0<r+g)
  have hsmall : ell≤2*(ell/(r+g))*(r+g) := by nlinarith
  apply (div_le_div_iff₀ hnR hell).mpr
  convert (by exact_mod_cast hsmall : (ell:ℝ)≤2*((ell/(r+g):ℕ):ℝ)*((r:ℝ)+g)) using 1 <;> ring

/-- Pisot word-frequency estimate with an explicit alternative logarithmic digit
constant and the exact `2(r+g)/ell` block factor. -/
theorem dyadic_greedy_tv_window (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β)
    {x : ℝ} (hx : x∈Ico (0:ℝ) 1) (ell r g J : ℕ) (hr : 0<r) (hJ : 0<J)
    (hfit : 2*(r+g)≤ell) {Y ε : ℝ} (hY : 2≤Y) (he : 0≤ε)
    (hH : (ell:ℝ)*logb 2 β-(ell:ℝ)*ε≤
      averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
        (dyadicOrbitLaw (torusPowerOrbit β x (pisotDegree β)) Y) ell) :
    finiteTV (dyadicGreedyLaw β x r Y (by linarith)).mass (parryWordLaw hβ r).mass ≤
      2*(ell:ℝ)/Y+sqrt (log 2/2*
        ((2*((r:ℝ)+g)/(ell:ℝ))*((ell:ℝ)*ε+
          digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((ell:ℝ)+1)+
          max 0 (logb 2 (1/gibbsConstant hβ)))+
            logb 2 (1+parryMixingConstant hβ*parryMixingRate hβ^g))) := by
  have hell : 0<ell := by omega
  have hn := gapped_block_count_pos hr hfit
  have hh := dyadic_greedy_tv_of_integrated_entropy hβ D hx ell r g (ell/(r+g)) J
    hell hn hJ gapped_block_fits hY hH
  have hnum : 0≤(ell:ℝ)*ε+digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((ell:ℝ)+1)+
      max 0 (logb 2 (1/gibbsConstant hβ)) := by
    have hc:=digitFiberRateConstant_nonneg hβ (digitGridSize hβ D J)
    have hl:=log_nonneg (show 1≤(ell:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) ell])
    positivity
  have hmul := mul_le_mul_of_nonneg_left (gapped_block_count_reciprocal hr hfit) hnum
  have hfirst : ((ell:ℝ)*ε+digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((ell:ℝ)+1)+
      logb 2 (1/gibbsConstant hβ))/(ell/(r+g):ℕ)≤
      (2*((r:ℝ)+g)/(ell:ℝ))*((ell:ℝ)*ε+
        digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((ell:ℝ)+1)+
        max 0 (logb 2 (1/gibbsConstant hβ))) := by
    calc
      _ ≤ ((ell:ℝ)*ε+digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((ell:ℝ)+1)+
        max 0 (logb 2 (1/gibbsConstant hβ)))/(ell/(r+g):ℕ) := by
          gcongr; exact le_max_right _ _
      _ ≤ _ := by convert hmul using 1 <;> ring
  exact hh.trans (add_le_add le_rfl (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (add_le_add hfirst le_rfl) (by positivity))))

end LambertDigits.Rates.Pisot
