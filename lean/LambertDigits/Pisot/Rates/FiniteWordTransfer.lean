import LambertDigits.Pisot.Rates.GappedReference
import LambertDigits.Rates.Pisot.NearbyWordRate

/-! # Finite word transfer with the certified Parry data

`thm:rate-pisot`: the actual nearby-window entropy bound implies
the finite total-variation estimate with the searched mixing constants.
-/
noncomputable section
open Finset Set Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Probability
open LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Rates LambertDigits.Rates.Parry LambertDigits.Rates.Pisot
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Pisot.Rates
variable {β x : ℝ}

/-- `thm:rate-pisot`: the unchanged finite transfer with the searched reference constants.
-/
theorem dyadic_greedy_tv_of_entropy (hβ : IsPisot β) (hx : x∈Ico (0:ℝ) 1)
    (ell r g n : ℕ) (hn : 0<n)
    (hfit : ∀ i : Fin n,i.val*(r+g)+r≤ell) {Y ε : ℝ} (hY : 2≤Y)
    (hH : (ell:ℝ)*logb 2 β-(ell:ℝ)*ε≤empiricalNamesEntropy (greedyDigit β x) ell Y) :
    finiteTV (dyadicGreedyLaw β x r Y (by linarith)).mass (parryWordLaw hβ r).mass ≤
      2*(ell:ℝ)/Y+sqrt (log 2/2*
        (((ell:ℝ)*ε+logb 2 (1/gibbsConstant hβ))/(n:ℝ)+
          logb 2 (1+searchedMixingConstant hβ*searchedMixingRate hβ^g))) := by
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

/-- `thm:rate-pisot`: the unchanged finite transfer with the searched reference constants.
-/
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
            logb 2 (1+searchedMixingConstant hβ*searchedMixingRate hβ^g))) := by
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

/-- `thm:rate-pisot`: the unchanged finite transfer with the searched reference constants.
-/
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
            logb 2 (1+searchedMixingConstant hβ*searchedMixingRate hβ^g))) := by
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

/-- `thm:rate-pisot`: the unchanged finite transfer with the searched reference constants.
-/
theorem greedy_tv_from_near_entropy (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β)
    (hx : x∈Ico (0:ℝ) 1) (ell r g J : ℕ) (hr : 0<r) (hJ : 0<J)
    (hfit : 2*(r+g)≤ell) {Y V theta E : ℝ}
    (ht : 0<theta) (htm : theta≤1/6) (hY : 2/theta≤Y) (hYell : 2*(ell:ℝ)≤Y)
    (hlo : Y≤V) (hhi : V≤(1+theta)*Y) (hE : 0≤E)
    (hH : (ell:ℝ)*logb 2 β-3*(ell:ℝ)*E/theta≤
      averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
        (dyadicOrbitLaw (torusPowerOrbit β x (pisotDegree β)) V) ell) :
    finiteTV (dyadicGreedyLaw β x r Y
      (by have hh:=rate_scale_two_le ht (by linarith) hY; linarith)).mass
      (parryWordLaw hβ r).mass ≤
      3*theta+2*(ell:ℝ)/Y+sqrt (log 2/2*
        ((2*((r:ℝ)+g)/(ell:ℝ))*(3*(ell:ℝ)*E/theta+
          digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((ell:ℝ)+1)+
          max 0 (logb 2 (1/gibbsConstant hβ)))+
            logb 2 (1+searchedMixingConstant hβ*searchedMixingRate hβ^g))) := by
  have hY2:=rate_scale_two_le ht (by linarith) hY
  have hV2 : 2≤V := hY2.trans hlo
  have he : (ell:ℝ)*(3*E/theta)=3*(ell:ℝ)*E/theta := by ring
  have hHd : (ell:ℝ)*logb 2 β-(ell:ℝ)*(3*E/theta)≤
      averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
        (dyadicOrbitLaw (torusPowerOrbit β x (pisotDegree β)) V) ell := by rwa [he]
  have hv := dyadic_greedy_tv_window hβ D hx ell r g J hr hJ hfit hV2
    (by positivity : 0≤3*E/theta) hHd
  rw [he] at hv
  have hn := dyadic_near_scale_tv (fun m => finiteGreedyWord β r m x) ht htm hY hlo hhi
  have hn' : finiteTV (dyadicGreedyLaw β x r Y (by linarith)).mass
      (dyadicGreedyLaw β x r V (by linarith)).mass≤3*theta := hn
  have hb : 2*(ell:ℝ)/V≤2*(ell:ℝ)/Y :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) hlo
  have hh := (finiteTV_triangle _ (dyadicGreedyLaw β x r V (by linarith)).mass _).trans
    (add_le_add hn' hv)
  exact hh.trans (by linarith)

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.dyadic_greedy_tv_of_entropy
#print axioms LambertDigits.Pisot.Rates.dyadic_greedy_tv_of_integrated_entropy
#print axioms LambertDigits.Pisot.Rates.dyadic_greedy_tv_window
#print axioms LambertDigits.Pisot.Rates.greedy_tv_from_near_entropy
