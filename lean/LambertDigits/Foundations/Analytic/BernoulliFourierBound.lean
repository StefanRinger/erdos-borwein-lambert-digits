import LambertDigits.Foundations.Analytic.BernoulliFourierIdentity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
open Finset MeasureTheory LambertDigits.Digits.Foundation.Resonant
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000

/-- Paper: zero:local, the printed finite Gaussian integral
majorizes every atom of the actual independent Bernoulli count.
-/
theorem bernoulliAtomGaussianIntegral (q : ℕ → ℝ) (P : Finset ℕ)
    (hq : ∀p∈P,0≤q p ∧ q p≤1) (k : ℕ) :
    bernoulliLawAtom q P k ≤
      (∫θ in -Real.pi..Real.pi,
        Real.exp (-2*bernoulliVariance q P*θ^2/Real.pi^2))/(2*Real.pi) := by
  have ha : 0≤bernoulliLawAtom q P k := by
    unfold bernoulliLawAtom
    apply sum_nonneg
    intro d hd
    exact bernoulliLawWeight_nonneg hq (mem_powerset.mp (mem_filter.mp hd).1)
  have hpi : 0<2*Real.pi := by positivity
  have hn := congrArg norm (bernoulliAtomFourierIntegral q P k)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpi] at hn
  rw [hn]
  apply div_le_div_of_nonneg_right _ hpi.le
  apply (intervalIntegral.norm_integral_le_integral_norm
    (by linarith [Real.pi_pos] : -Real.pi≤Real.pi)).trans
  apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
  · exact (by unfold bernoulliCharacteristic; fun_prop : Continuous (fun θ : ℝ => ‖bernoulliCharacteristic q P θ * Complex.exp (-(θ:ℂ)*(k:ℂ)*Complex.I)‖)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun θ : ℝ => Real.exp (-2*bernoulliVariance q P*θ^2/Real.pi^2))).intervalIntegrable _ _
  · intro θ hθ
    have hp : ‖Complex.exp (-(θ:ℂ)*(k:ℂ)*Complex.I)‖=1 := by
      convert Complex.norm_exp_ofReal_mul_I (-θ*(k:ℝ)) using 1 <;> push_cast <;> ring
    rw [norm_mul,hp,mul_one]
    exact bernoulliCharacteristicGaussian q P hq θ (abs_le.mpr hθ)

/-- Paper: zero:local, the exact displayed Gaussian
integral is at most the reciprocal of the positive standard deviation.
-/
theorem gaussianIntegralInvSigma (v : ℝ) (hv : 0<v) :
    (∫θ in -Real.pi..Real.pi, Real.exp (-2*v*θ^2/Real.pi^2))/(2*Real.pi)
      ≤1/Real.sqrt v := by
  have hpi : 0<2*Real.pi := by positivity
  let b : ℝ := 2*v/Real.pi^2
  have hb : 0<b := by dsimp [b]; positivity
  have he (θ:ℝ) : -2*v*θ^2/Real.pi^2 = -b*θ^2 := by dsimp [b]; ring
  simp_rw [he]
  have hint : (∫θ in -Real.pi..Real.pi, Real.exp (-b*θ^2)) ≤
      Real.sqrt (Real.pi/b) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact (setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
      (ae_of_all _ (fun x => (Real.exp_pos _).le))).trans_eq (integral_gaussian b)
  apply (div_le_div_of_nonneg_right hint hpi.le).trans
  apply (div_le_iff₀ hpi).mpr
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · have hs : (Real.sqrt v)^2=v := Real.sq_sqrt hv.le
    have hp : 0<Real.pi := Real.pi_pos
    have hsv : 0<Real.sqrt v := Real.sqrt_pos.mpr hv
    dsimp [b]
    field_simp
    nlinarith [Real.pi_le_four]

/-- Paper: zero:local, the complete finite Fourier
chain, keeping its integral and the literal reciprocal standard deviation.
-/
theorem bernoulliFourierChain (q : ℕ → ℝ) (P : Finset ℕ)
    (hq : ∀p∈P,0≤q p ∧ q p≤1) (hv : 0<bernoulliVariance q P) (k : ℕ) :
    bernoulliLawAtom q P k ≤
      (∫θ in -Real.pi..Real.pi,
        Real.exp (-2*bernoulliVariance q P*θ^2/Real.pi^2))/(2*Real.pi) ∧
    (∫θ in -Real.pi..Real.pi,
        Real.exp (-2*bernoulliVariance q P*θ^2/Real.pi^2))/(2*Real.pi)
      ≤1/Real.sqrt (bernoulliVariance q P) :=
  ⟨bernoulliAtomGaussianIntegral q P hq k,gaussianIntegralInvSigma _ hv⟩

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.bernoulliAtomGaussianIntegral
#print axioms LambertDigits.Foundations.Analytic.gaussianIntegralInvSigma
#print axioms LambertDigits.Foundations.Analytic.bernoulliFourierChain
