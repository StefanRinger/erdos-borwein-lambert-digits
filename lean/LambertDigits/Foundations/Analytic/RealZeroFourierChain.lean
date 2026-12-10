import LambertDigits.Foundations.Analytic.RealZeroVariance
import LambertDigits.Foundations.Analytic.BernoulliFourierBound

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Digits.Foundation.Resonant
open scoped BigOperators Classical Topology
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence
set_option maxHeartbeats 800000

/-- Paper: zero:local, Fourier inversion bounds the
supremum of all count atoms by the displayed Gaussian integral.
-/
theorem bernoulliSupremumGaussianIntegral (q : ℕ → ℝ) (P : Finset ℕ)
    (hq : ∀p∈P,0≤q p ∧ q p≤1) :
    sSup (Set.range (bernoulliLawAtom q P)) ≤
      (∫θ in -Real.pi..Real.pi,
        Real.exp (-2*bernoulliVariance q P*θ^2/Real.pi^2))/(2*Real.pi) := by
  apply csSup_le (Set.range_nonempty _)
  rintro b ⟨k,rfl⟩
  exact bernoulliAtomGaussianIntegral q P hq k

/-- Paper: zero:local, the literal complete Fourier
chain on every sufficiently large real source scale. Its count law is
the original finite independent-prime law, with no density assumption.
-/
theorem realZeroFourierChain {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {u : ℝ} (hu : 1≤u) :
    ∀ᶠ N : ℝ in atTop,
      activeMass P N/2≤realZeroVariance P u N ∧
      (∀θ:ℝ,|θ|≤Real.pi →
        ‖bernoulliCharacteristic (fun p => (p:ℝ)⁻¹) (realZeroActiveWindow P u N) θ‖ ≤
          Real.exp (-2*realZeroVariance P u N*θ^2/Real.pi^2)) ∧
      sSup (Set.range (bernoulliAtom (realZeroActiveWindow P u N))) ≤
        (∫θ in -Real.pi..Real.pi,
          Real.exp (-2*realZeroVariance P u N*θ^2/Real.pi^2))/(2*Real.pi) ∧
      (∫θ in -Real.pi..Real.pi,
          Real.exp (-2*realZeroVariance P u N*θ^2/Real.pi^2))/(2*Real.pi)
        ≤1/Real.sqrt (realZeroVariance P u N) ∧
      1/Real.sqrt (realZeroVariance P u N) ≤2/Real.sqrt (activeMass P N) := by
  filter_upwards [realZeroVarianceHalf hdiv hu] with N hN
  have hq : ∀p∈realZeroActiveWindow P u N,0≤(p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹≤1 := by
    intro p hp
    have hp2 : (2:ℝ)≤p := by
      exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
    refine ⟨by positivity,?_⟩
    rw [inv_le_one₀ (by linarith)]
    linarith
  have hA : 0<activeMass P N := by linarith [hN.1]
  have hv : 0<realZeroVariance P u N := by linarith [hN.2]
  refine ⟨hN.2,?_,?_,gaussianIntegralInvSigma _ hv,?_⟩
  · intro θ hθ
    exact bernoulliCharacteristicGaussian _ _ hq θ hθ
  · exact bernoulliSupremumGaussianIntegral _ _ hq
  · have hsA : 0<Real.sqrt (activeMass P N) := Real.sqrt_pos.mpr hA
    have hsv : 0<Real.sqrt (realZeroVariance P u N) := Real.sqrt_pos.mpr hv
    apply (div_le_div_iff₀ hsv hsA).mpr
    have hroot : Real.sqrt (activeMass P N)≤2*Real.sqrt (realZeroVariance P u N) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      nlinarith [Real.sq_sqrt hA.le,Real.sq_sqrt hv.le,hN.2]
    simpa using hroot

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.bernoulliSupremumGaussianIntegral
#print axioms LambertDigits.Foundations.Analytic.realZeroFourierChain
