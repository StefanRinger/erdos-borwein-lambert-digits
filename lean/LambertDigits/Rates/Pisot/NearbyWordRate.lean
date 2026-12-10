import LambertDigits.Rates.Pisot.ConditionalWordWindow

/-! # The finite Pisot discrepancy at the original arithmetic scale -/
noncomputable section
open Finset Set Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Probability LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Rates.Parry
open scoped Classical
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {β x : ℝ}

/-- The literal good-dilation estimate, before optimizing its scalar parameters.
No reference-law, Gibbs, mixing or digit-coding premise remains. -/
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
            logb 2 (1+parryMixingConstant hβ*parryMixingRate hβ^g))) := by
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

#print axioms greedy_tv_from_near_entropy
end LambertDigits.Rates.Pisot
