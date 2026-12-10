import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise estimates for the local Skellam law

These are analytic estimates for the exact characteristic function, before
the Fourier coefficient is identified with a Poisson difference mass.
The fourth order remainder supplies the relative O(μ⁻¹) error at zero.
-/

noncomputable section

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), the global fourth order
upper bound used to compare the Skellam characteristic function with a Gaussian. -/
theorem cosineUpperQuartic (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices h : ∀ y : ℝ, 0 ≤ y →
      Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 by
    have hfour : |x| ^ 4 = x ^ 4 := by
      calc
        |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        _ = x ^ 4 := by ring
    simpa only [Real.cos_abs, sq_abs, hfour] using h |x| (abs_nonneg x)
  intro y hy
  let f : ℝ → ℝ := fun z => 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z
  have hderiv (z : ℝ) : deriv f z = Real.sin z - z + z ^ 3 / 6 := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro z hz
    rw [hderiv]
    have hz' : 0 ≤ z := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hz)
    have := Real.sin_ge_sub_cube hz'
    linarith
  have hf := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy
  simpa only [f, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (4 : ℕ) ≠ 0), zero_div, sub_zero, add_zero,
    Real.cos_zero, sub_self, sub_nonneg] using hf

/-- Paper: app:proof-single-gap (Appendix C.2), the signed cosine remainder
is nonnegative and has a uniform fourth order bound. -/
theorem cosineQuadraticRemainder (x : ℝ) :
    0 ≤ x ^ 2 - 2 * (1 - Real.cos x) ∧
      x ^ 2 - 2 * (1 - Real.cos x) ≤ x ^ 4 / 12 := by
  constructor
  · have := Real.one_sub_sq_div_two_le_cos (x := x)
    linarith
  · have := cosineUpperQuartic x
    linarith

/-- Paper: app:proof-single-gap (Appendix C.2), the exact exponent has a
Gaussian lower bound throughout the Fourier integration interval. -/
theorem cosineGaussianLowerBound {x : ℝ} (hx : |x| ≤ Real.pi) :
    4 / Real.pi ^ 2 * x ^ 2 ≤ 2 * (1 - Real.cos x) := by
  have := Real.cos_le_one_sub_mul_cos_sq hx
  rw [show 4 / Real.pi ^ 2 * x ^ 2 = 2 * (2 / Real.pi ^ 2 * x ^ 2) by ring]
  linarith

/-- Paper: app:proof-single-gap (Appendix C.2), a one-sided exponential
comparison retaining the Gaussian damping factor. -/
theorem exponentialDifferenceBound {A B D G : ℝ}
    (hAB : A ≤ B) (hD : B - A ≤ D) (hG : G ≤ A) :
    0 ≤ Real.exp (-A) - Real.exp (-B) ∧
      Real.exp (-A) - Real.exp (-B) ≤ D * Real.exp (-G) := by
  have hnon : 0 ≤ B - A := sub_nonneg.mpr hAB
  have hDnon : 0 ≤ D := hnon.trans hD
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hAB))
  · have hsmall : 1 - Real.exp (-(B - A)) ≤ B - A := by
      have := Real.one_sub_le_exp_neg (B - A)
      linarith
    calc
      Real.exp (-A) - Real.exp (-B) =
          (1 - Real.exp (-(B - A))) * Real.exp (-A) := by
        rw [sub_mul, one_mul, ← Real.exp_add]
        congr 1
        congr 1
        ring
      _ ≤ (B - A) * Real.exp (-A) :=
        mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
      _ ≤ D * Real.exp (-A) :=
        mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
      _ ≤ D * Real.exp (-G) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hG)) hDnon

/-- Paper: app:proof-single-gap (Appendix C.2), a fully quantitative
pointwise comparison of the Skellam and Gaussian integrands. -/
theorem skellamGaussianIntegrandBound {μ x : ℝ} (hμ : 0 ≤ μ)
    (hx : |x| ≤ Real.pi) :
    0 ≤ Real.exp (-2 * μ * (1 - Real.cos x)) - Real.exp (-μ * x ^ 2) ∧
      Real.exp (-2 * μ * (1 - Real.cos x)) - Real.exp (-μ * x ^ 2) ≤
        (μ * x ^ 4 / 12) * Real.exp (-(4 * μ / Real.pi ^ 2) * x ^ 2) := by
  obtain ⟨hl, hu⟩ := cosineQuadraticRemainder x
  have hl' := mul_nonneg hμ hl
  have hu' := mul_le_mul_of_nonneg_left hu hμ
  have hg := mul_le_mul_of_nonneg_left (cosineGaussianLowerBound hx) hμ
  have hh := exponentialDifferenceBound
    (A := 2 * μ * (1 - Real.cos x)) (B := μ * x ^ 2)
    (D := μ * x ^ 4 / 12) (G := 4 * μ / Real.pi ^ 2 * x ^ 2)
    (by nlinarith) (by nlinarith) (by convert hg using 1 <;> ring)
  convert hh using 1 <;> ring

end LambertDigits.Pairs.FixedGap
