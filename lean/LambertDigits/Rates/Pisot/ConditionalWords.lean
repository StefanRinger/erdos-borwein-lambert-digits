import LambertDigits.Rates.Pisot.EmpiricalWords
import LambertDigits.Rates.Pisot.DigitDyadicEntropy
import LambertDigits.Rates.Parry.ShiftMixture

/-! # The finite Pisot word estimate against the actual Parry reference

All source laws, shifted positions, admissibility,
Gibbs constants and mixing constants are the literal objects proved above.
-/
noncomputable section
open Finset Set Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Probability LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Rates.Parry
open scoped Classical
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {β x : ℝ}

/-- The finite total-variation estimate from actual long-word entropy. -/
theorem dyadic_greedy_tv_of_entropy (hβ : IsPisot β) (hx : x∈Ico (0:ℝ) 1)
    (ell r g n : ℕ) (hn : 0<n)
    (hfit : ∀ i : Fin n,i.val*(r+g)+r≤ell) {Y ε : ℝ} (hY : 2≤Y)
    (hH : (ell:ℝ)*logb 2 β-(ell:ℝ)*ε≤empiricalNamesEntropy (greedyDigit β x) ell Y) :
    finiteTV (dyadicGreedyLaw β x r Y (by linarith)).mass (parryWordLaw hβ r).mass ≤
      2*(ell:ℝ)/Y+sqrt (log 2/2*
        (((ell:ℝ)*ε+logb 2 (1/gibbsConstant hβ))/(n:ℝ)+
          logb 2 (1+parryMixingConstant hβ*parryMixingRate hβ^g))) := by
  let S := dyadicSample Y (by linarith : 1≤Y)
  let p : Fin n→Law (FiniteGreedyWord β r) := fun i =>
    pathMarginalLaw (imageLaw (dyadicGreedyLaw β x ell Y (by linarith))
      (gappedProjection β ell r g n hfit)) i
  have hb := dyadic_parry_reference_blocks_mean_kl_bits hβ hx ell r g n hn hfit Y
    (by linarith : 1≤Y) hH
  have hpin := mean_kl_tv_bound hn p (parryWordLaw hβ r)
    (dyadic_gapped_marginal_absoluteContinuous hβ hx ell r g n hfit Y (by linarith)) hb
  have hp : p=(fun i => observedSampleLaw S
      (fun m => finiteGreedyWord β r (m+i.val*(r+g)) x)) := by
    funext i
    apply law_eq_of_mass_eq
    funext w
    exact dyadic_gapped_marginal (β:=β) (x:=x) ell r g n hfit Y (by linarith) i w
  have hshift := dyadic_shift_mean_tv (ell:=ell) hn (fun i : Fin n => i.val*(r+g))
    (fun i => by have hi := hfit i; omega) hY (fun m => finiteGreedyWord β r m x)
  rw [←hp] at hshift
  have hq : observedSampleLaw S (fun m => finiteGreedyWord β r m x)=
      dyadicGreedyLaw β x r Y (by linarith) := rfl
  change finiteTV (meanLaw hn p).mass (observedSampleLaw S _).mass≤_ at hshift
  rw [hq] at hshift
  have hshift' : finiteTV (dyadicGreedyLaw β x r Y (by linarith)).mass
      (meanLaw hn p).mass≤2*(ell:ℝ)/Y := by
    convert hshift using 1
    unfold finiteTV finiteL1
    simp only [abs_sub_comm]
  exact (finiteTV_triangle _ (meanLaw hn p).mass _).trans (add_le_add hshift' hpin)

/-- The integrated cube entropy input implies the
literal finite word estimate. The explicit fixed-grid digit cost is used. -/
theorem dyadic_greedy_tv_of_integrated_entropy (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β)
    (hx : x∈Ico (0:ℝ) 1) (ell r g n J : ℕ) (hell : 0<ell) (hn : 0<n) (hJ : 0<J)
    (hfit : ∀ i : Fin n,i.val*(r+g)+r≤ell) {Y ε : ℝ} (hY : 2≤Y)
    (hH : (ell:ℝ)*logb 2 β-(ell:ℝ)*ε≤
      averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
        (dyadicOrbitLaw (torusPowerOrbit β x (pisotDegree β)) Y) ell) :
    finiteTV (dyadicGreedyLaw β x r Y (by linarith)).mass (parryWordLaw hβ r).mass ≤
      2*(ell:ℝ)/Y+sqrt (log 2/2*
        (((ell:ℝ)*ε+digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((ell:ℝ)+1)+
          logb 2 (1/gibbsConstant hβ))/(n:ℝ)+
            logb 2 (1+parryMixingConstant hβ*parryMixingRate hβ^g))) := by
  have hellR : (0:ℝ)<ell := Nat.cast_pos.mpr hell
  let cost := digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((ell:ℝ)+1)
  have hcomp := averagedCubeBlockEntropy_le_greedy_entropy hβ D hx
    (show 1≤ell by omega) J hJ (by linarith : 1≤Y)
  have hHd : (ell:ℝ)*logb 2 β-(ell:ℝ)*(ε+cost/(ell:ℝ))≤
      empiricalNamesEntropy (greedyDigit β x) ell Y := by
    have he : (ell:ℝ)*(ε+cost/(ell:ℝ))=(ell:ℝ)*ε+cost := by field_simp <;> ring
    rw [he]
    dsimp only [cost]
    linarith
  have hh := dyadic_greedy_tv_of_entropy hβ hx ell r g n hn hfit hY hHd
  have he : (ell:ℝ)*(ε+cost/(ell:ℝ))=(ell:ℝ)*ε+cost := by field_simp <;> ring
  rw [he] at hh
  exact hh

#print axioms dyadic_greedy_tv_of_entropy
#print axioms dyadic_greedy_tv_of_integrated_entropy
end LambertDigits.Rates.Pisot
