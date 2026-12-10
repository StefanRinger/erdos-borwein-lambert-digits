import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RankinModel
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Finset LambertDigits.Digits.Foundation.Resonant
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000

/-- Paper: zero:local, the literal finite variance.
-/
def bernoulliVariance (q : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, q p*(1-q p)

/-- Paper: zero:local, the exact finite characteristic product.
-/
def bernoulliCharacteristic (q : ℕ → ℝ) (P : Finset ℕ) (θ : ℝ) : ℂ :=
  ∏ p ∈ P, (((1-q p:ℝ):ℂ)+(q p:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))

/-- Paper: zero:local, the exact single Bernoulli norm square.
-/
theorem bernoulliFactorNormSq (q θ : ℝ) :
    ‖((1-q:ℝ):ℂ)+(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖^2 =
      1-2*q*(1-q)*(1-Real.cos θ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
  have ht := congrArg (fun x : ℝ => q^2*x) (Real.sin_sq_add_cos_sq θ)
  nlinarith

/-- Paper: zero:local, the Gaussian majorant for one
actual Bernoulli factor on the full printed frequency interval.
-/
theorem bernoulliFactorNormGaussian (q θ : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ : |θ| ≤ Real.pi) :
    ‖((1-q:ℝ):ℂ)+(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖ ≤
      Real.exp (-2*q*(1-q)*θ^2/Real.pi^2) := by
  have hv : 0 ≤ q*(1-q) := mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_mul_cos_sq hθ)
    (show 0 ≤ 2*q*(1-q) by nlinarith)
  have he := Real.add_one_le_exp (-4*q*(1-q)*θ^2/Real.pi^2)
  have hs : ‖((1-q:ℝ):ℂ)+(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖^2 ≤
      Real.exp (-4*q*(1-q)*θ^2/Real.pi^2) := by
    rw [bernoulliFactorNormSq]
    simp only [div_eq_mul_inv] at hc he ⊢
    nlinarith only [hc,he]
  have hexp : (Real.exp (-2*q*(1-q)*θ^2/Real.pi^2))^2 =
      Real.exp (-4*q*(1-q)*θ^2/Real.pi^2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hexp] at hs
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hs

/-- Paper: zero:local, the literal Gaussian
characteristic-function estimate for independent finite Bernoulli counts.
-/
theorem bernoulliCharacteristicGaussian (q : ℕ → ℝ) (P : Finset ℕ)
    (hq : ∀p∈P,0 ≤ q p ∧ q p ≤ 1) (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    ‖bernoulliCharacteristic q P θ‖ ≤
      Real.exp (-2*bernoulliVariance q P*θ^2/Real.pi^2) := by
  unfold bernoulliCharacteristic
  rw [norm_prod]
  calc
    _ ≤ ∏p∈P,Real.exp (-2*q p*(1-q p)*θ^2/Real.pi^2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      exact bernoulliFactorNormGaussian (q p) θ (hq p hp).1 (hq p hp).2 hθ
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [bernoulliVariance,div_eq_mul_inv,sum_mul,mul_sum]
      apply sum_congr rfl
      intro p hp
      ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.bernoulliFactorNormSq
#print axioms LambertDigits.Foundations.Analytic.bernoulliFactorNormGaussian
#print axioms LambertDigits.Foundations.Analytic.bernoulliCharacteristicGaussian
