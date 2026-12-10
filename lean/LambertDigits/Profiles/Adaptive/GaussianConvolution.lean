import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The entire Gaussian convolution of the actual bounded phase

The local integrable derivative majorant is explicit. No analytic
continuation principle is added as an assumption.
-/
noncomputable section
open Filter Set MeasureTheory Complex
open scoped Classical Topology RealInnerProductSpace
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
def gaussianLaplaceKernel (u : ℝ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  u x * Complex.exp (((-x ^ 2 / 2 : ℝ) : ℂ) + z * (x : ℂ))

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
def gaussianLaplaceTransform (u : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, gaussianLaplaceKernel u z x

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
def entireGaussianConvolution (u : ℝ → ℂ) (z : ℂ) : ℂ :=
  (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * Complex.exp (-(z ^ 2) / 2) * gaussianLaplaceTransform u z

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianLaplaceKernelMeasurable {u : ℝ → ℂ}
    (hu : AEStronglyMeasurable u volume) (z : ℂ) :
    AEStronglyMeasurable (gaussianLaplaceKernel u z) volume := by
  apply hu.mul
  exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianLaplaceExponentBound {z : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hz : ‖z‖ ≤ R) (x : ℝ) :
    -x ^ 2 / 2 + z.re * x ≤ R ^ 2 - (1 / 4 : ℝ) * x ^ 2 := by
  have ha : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz
  have hs : z.re ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z.re) hR).mpr ha
  nlinarith [sq_nonneg (x / 2 - z.re)]

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianLaplaceKernelNormBound {u : ℝ → ℂ}
    (hu : ∀ x, ‖u x‖ ≤ 1) {z : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hz : ‖z‖ ≤ R) (x : ℝ) :
    ‖gaussianLaplaceKernel u z x‖ ≤
      Real.exp (R ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
  rw [gaussianLaplaceKernel, norm_mul, Complex.norm_exp]
  have he : (((-x ^ 2 / 2 : ℝ) : ℂ) + z * (x : ℂ)).re =
      -x ^ 2 / 2 + z.re * x := by simp [pow_two]
  rw [he]
  calc
    ‖u x‖ * Real.exp (-x ^ 2 / 2 + z.re * x)
        ≤ Real.exp (-x ^ 2 / 2 + z.re * x) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hu x) (Real.exp_pos _).le
    _ ≤ Real.exp (R ^ 2 - (1 / 4 : ℝ) * x ^ 2) :=
      Real.exp_le_exp.mpr (gaussianLaplaceExponentBound hR hz x)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianLaplaceKernelIntegrable {u : ℝ → ℂ}
    (hu : AEStronglyMeasurable u volume) (hbound : ∀ x, ‖u x‖ ≤ 1) (z : ℂ) :
    Integrable (gaussianLaplaceKernel u z) := by
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
    (Real.exp (‖z‖ ^ 2))).mono' (gaussianLaplaceKernelMeasurable hu z)
      (ae_of_all _ fun x => gaussianLaplaceKernelNormBound hbound (norm_nonneg z) le_rfl x)

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianLaplaceKernelHasDerivative (u : ℝ → ℂ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun w : ℂ => gaussianLaplaceKernel u w x)
      (gaussianLaplaceKernel u z x * (x : ℂ)) z := by
  have hd := (((hasDerivAt_id z).mul_const (x : ℂ)).const_add
    (((-x ^ 2 / 2 : ℝ) : ℂ))).cexp.const_mul (u x)
  simpa only [id_eq, one_mul, gaussianLaplaceKernel, mul_assoc] using hd

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianLaplaceTransformEntire {u : ℝ → ℂ}
    (hu : AEStronglyMeasurable u volume) (hbound : ∀ x, ‖u x‖ ≤ 1) :
    AnalyticOnNhd ℂ (gaussianLaplaceTransform u) Set.univ := by
  apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
  intro z
  let R : ℝ := ‖z‖ + 1
  let majorante : ℝ → ℝ := fun x =>
    Real.exp (R ^ 2) * (|x| * Real.exp (-(1 / 4 : ℝ) * x ^ 2))
  have hmajorante : Integrable majorante := by
    have hi := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).abs
    have hi' : Integrable (fun x : ℝ => |x| * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) := by
      simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using hi
    exact hi'.const_mul _
  have hderivmeas : AEStronglyMeasurable
      (fun x : ℝ => gaussianLaplaceKernel u z x * (x : ℂ)) volume :=
    (gaussianLaplaceKernelMeasurable hu z).mul continuous_ofReal.aestronglyMeasurable
  have hlocal : ∀ᵐ x : ℝ, ∀ w ∈ Metric.ball z 1,
      ‖gaussianLaplaceKernel u w x * (x : ℂ)‖ ≤ majorante x := by
    apply ae_of_all
    intro x w hw
    have hwR : ‖w‖ ≤ R := by
      have htri := norm_add_le (w - z) z
      have hdist : ‖w - z‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
      dsimp [R]
      have hadd : w - z + z = w := by ring
      rw [hadd] at htri
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := gaussianLaplaceKernelNormBound hbound
      (by dsimp [R]; positivity : 0 ≤ R) hwR x
    dsimp [majorante]
    nlinarith [mul_le_mul_of_nonneg_right hb (abs_nonneg x)]
  have hdiff : ∀ᵐ x : ℝ, ∀ w ∈ Metric.ball z 1,
      HasDerivAt (fun w => gaussianLaplaceKernel u w x)
        (gaussianLaplaceKernel u w x * (x : ℂ)) w :=
    ae_of_all _ fun x w _ => gaussianLaplaceKernelHasDerivative u w x
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall fun w => gaussianLaplaceKernelMeasurable hu w)
    (gaussianLaplaceKernelIntegrable hu hbound z) hderivmeas hlocal hmajorante hdiff
  exact h.2.differentiableAt

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianConvolutionEntire {u : ℝ → ℂ}
    (hu : AEStronglyMeasurable u volume) (hbound : ∀ x, ‖u x‖ ≤ 1) :
    AnalyticOnNhd ℂ (entireGaussianConvolution u) Set.univ := by
  have he : Differentiable ℂ (fun z : ℂ => Complex.exp (-(z ^ 2) / 2)) := by
    apply Differentiable.cexp
    fun_prop
  apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
  exact ((differentiable_const (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)).mul he).mul
    (Complex.analyticOnNhd_univ_iff_differentiable.mp (gaussianLaplaceTransformEntire hu hbound))

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.gaussianLaplaceKernelMeasurable
#print axioms LambertDigits.Profiles.Adaptive.gaussianLaplaceExponentBound
#print axioms LambertDigits.Profiles.Adaptive.gaussianLaplaceKernelNormBound
#print axioms LambertDigits.Profiles.Adaptive.gaussianLaplaceKernelIntegrable
#print axioms LambertDigits.Profiles.Adaptive.gaussianLaplaceKernelHasDerivative
#print axioms LambertDigits.Profiles.Adaptive.gaussianLaplaceTransformEntire
#print axioms LambertDigits.Profiles.Adaptive.gaussianConvolutionEntire
