import LambertDigits.Rates.Pisot.DigitFiberRate
import LambertDigits.Pisot.Transfer.CubeLimitingEntropy

/-! # The finite dyadic and integrated digit entropy comparison -/
noncomputable section
open Finset Filter Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Averages.MatrixCore
open scoped Classical Topology Matrix
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false

/-- Literal empirical cube entropy for the original power orbit is the
entropy of the finite sample used in the digit-fiber theorem. -/
theorem cubeBlockEntropy_powerOrbit_sample {β x : ℝ} (hβ : IsPisot β)
    (J : ℕ) (hJ : 0<J) (θ : CubeTheta (pisotDegree β) J) (r : ℕ)
    {Y : ℝ} (hY : 1≤Y) :
    cubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
      (dyadicOrbitLaw (torusPowerOrbit β x (pisotDegree β)) Y) θ r =
    (LambertDigits.Averages.Sample.uniformOn (LambertDigits.Foundations.Entropy.positions Y)
      (LambertDigits.Averages.dyadicSet_nonempty hY)).H
      (fun n => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ.val
        (torusPowerOrbit β x (pisotDegree β) n) r 0) := by
  have hs : (LambertDigits.Foundations.Entropy.positions Y).Nonempty := LambertDigits.Averages.dyadicSet_nonempty hY
  let S := LambertDigits.Averages.Sample.uniformOn (LambertDigits.Foundations.Entropy.positions Y) hs
  let F := fun n => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ.val
        (torusPowerOrbit β x (pisotDegree β) n) r 0
  have he : cubeBlockMass (companionMatrix (minpoly ℤ β)) J hJ
      (dyadicOrbitLaw (torusPowerOrbit β x (pisotDegree β)) Y) θ r=S.law F := by
    funext w
    unfold cubeBlockMass
    rw [dyadicOrbitLaw_coe _ hY]
    change (finiteOrbitMeasure _ _).real
      ((fun z => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ.val z r 0) ⁻¹' {w})=_
    rw [finiteOrbitMeasure_observation_law _ _ hs]
  rw [cubeBlockEntropy,he,←LambertDigits.Averages.Sample.H_eq_finiteEntropy]

/-- Pointwise in the translation parameter, with the original dyadic
empirical distribution and the actual greedy digit sequence. -/
theorem cubeBlockEntropy_le_greedy_entropy {β x : ℝ} (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β)
    (hx : x∈Set.Ico (0:ℝ) 1) {r : ℕ} (hr : 1≤r) (J : ℕ) (hJ : 0<J)
    (θ : CubeTheta (pisotDegree β) J) {Y : ℝ} (hY : 1≤Y) :
    cubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
      (dyadicOrbitLaw (torusPowerOrbit β x (pisotDegree β)) Y) θ r ≤
      LambertDigits.Foundations.Entropy.empiricalNamesEntropy (greedyDigit β x) r Y+
        digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((r:ℝ)+1) := by
  rw [cubeBlockEntropy_powerOrbit_sample hβ J hJ θ r hY,
    LambertDigits.Foundations.Entropy.empirical_names_entropy_eq_sample _ _ _ (LambertDigits.Averages.dyadicSet_nonempty hY)]
  exact actual_digit_cube_entropy_logarithmic hβ D hx hr J hJ θ.val _

/-- The integrated comparison has exactly the same finite logarithmic
cost, since the translation measure is a probability measure. -/
theorem averagedCubeBlockEntropy_le_greedy_entropy {β x : ℝ} (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β)
    (hx : x∈Set.Ico (0:ℝ) 1) {r : ℕ} (hr : 1≤r) (J : ℕ) (hJ : 0<J)
    {Y : ℝ} (hY : 1≤Y) :
    averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
      (dyadicOrbitLaw (torusPowerOrbit β x (pisotDegree β)) Y) r ≤
      LambertDigits.Foundations.Entropy.empiricalNamesEntropy (greedyDigit β x) r Y+
        digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((r:ℝ)+1) := by
  letI := cubeThetaMeasure_isProbabilityMeasure (minpoly ℤ β).natDegree hJ
  have hh := integral_mono
    (integrable_cubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
      (dyadicOrbitLaw (torusPowerOrbit β x (pisotDegree β)) Y) r)
    (integrable_const (LambertDigits.Foundations.Entropy.empiricalNamesEntropy (greedyDigit β x) r Y+
      digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((r:ℝ)+1)))
    (fun θ => cubeBlockEntropy_le_greedy_entropy hβ D hx hr J hJ θ hY)
  simpa only [integral_const,probReal_univ,one_smul,averagedCubeBlockEntropy] using hh

#print axioms averagedCubeBlockEntropy_le_greedy_entropy
end LambertDigits.Rates.Pisot
