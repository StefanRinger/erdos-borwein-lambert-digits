import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Finite Cauchy shifting with explicit boundary majorants

The theorem uses only finite rectangles and Mathlib's Cauchy–Goursat
theorem. Orientation and length factors are fixed for the subsequent
Mellin kernel.
-/

noncomputable section
open Complex Set

namespace LambertDigits.PrimeInputs

def complexRectangle (a b T : ℝ) : Set ℂ :=
  Set.uIcc a b ×ℂ Set.uIcc (-T) T

/-- The orientation of the vertical shift, without infinite contours. -/
theorem rectangle_vertical_eq (F : ℂ → ℂ) (a b T : ℝ)
    (hF : DifferentiableOn ℂ F (complexRectangle a b T)) :
    (∫ y : ℝ in -T..T, F ((b : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ in -T..T, F ((a : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * ((∫ x : ℝ in a..b, F ((x : ℂ) - (T : ℂ) * Complex.I)) -
          (∫ x : ℝ in a..b, F ((x : ℂ) + (T : ℂ) * Complex.I))) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (⟨a, -T⟩ : ℂ) (⟨b, T⟩ : ℂ) hF
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, smul_eq_mul] at h
  have hh := congrArg (fun w : ℂ => -Complex.I * w) h
  have hI (w : ℂ) : (-Complex.I) * (Complex.I * w) = w := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  simp only [mul_add, mul_sub, mul_zero, hI] at hh
  linear_combination hh

/-- The norm on the right is bounded by the three remaining boundary integrals. -/
theorem rectangle_vertical_norm_le (F : ℂ → ℂ) (a b T : ℝ)
    (hF : DifferentiableOn ℂ F (complexRectangle a b T)) :
    ‖∫ y : ℝ in -T..T, F ((b : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ‖∫ y : ℝ in -T..T, F ((a : ℂ) + (y : ℂ) * Complex.I)‖ +
        ‖∫ x : ℝ in a..b, F ((x : ℂ) - (T : ℂ) * Complex.I)‖ +
          ‖∫ x : ℝ in a..b, F ((x : ℂ) + (T : ℂ) * Complex.I)‖ := by
  rw [rectangle_vertical_eq F a b T hF]
  have hA := norm_add_le
    (∫ y : ℝ in -T..T, F ((a : ℂ) + (y : ℂ) * Complex.I))
    (Complex.I * ((∫ x : ℝ in a..b, F ((x : ℂ) - (T : ℂ) * Complex.I)) -
      (∫ x : ℝ in a..b, F ((x : ℂ) + (T : ℂ) * Complex.I))))
  rw [norm_mul, Complex.norm_I, one_mul] at hA
  have hB := norm_sub_le
    (∫ x : ℝ in a..b, F ((x : ℂ) - (T : ℂ) * Complex.I))
    (∫ x : ℝ in a..b, F ((x : ℂ) + (T : ℂ) * Complex.I))
  linarith

/-- Constant majorants on the three remaining boundaries suffice. -/
theorem rectangle_vertical_sup_le (F : ℂ → ℂ) {a b T Mv Mh : ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T)
    (hF : DifferentiableOn ℂ F (complexRectangle a b T))
    (hv : ∀ y ∈ Icc (-T) T, ‖F ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Mv)
    (hlo : ∀ x ∈ Icc a b, ‖F ((x : ℂ) - (T : ℂ) * Complex.I)‖ ≤ Mh)
    (hhi : ∀ x ∈ Icc a b, ‖F ((x : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Mh) :
    ‖∫ y : ℝ in -T..T, F ((b : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * T * Mv + 2 * (b - a) * Mh := by
  have hT' : -T ≤ T := by linarith
  have hIv : ‖∫ y : ℝ in -T..T, F ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Mv * |T - -T| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hT'] at hy
    exact hv y ⟨hy.1.le, hy.2⟩
  have hIlo : ‖∫ x : ℝ in a..b, F ((x : ℂ) - (T : ℂ) * Complex.I)‖ ≤
      Mh * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    exact hlo x ⟨hx.1.le, hx.2⟩
  have hIhi : ‖∫ x : ℝ in a..b, F ((x : ℂ) + (T : ℂ) * Complex.I)‖ ≤
      Mh * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    exact hhi x ⟨hx.1.le, hx.2⟩
  have hrect := rectangle_vertical_norm_le F a b T hF
  rw [abs_of_nonneg (sub_nonneg.mpr hT')] at hIv
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hIlo hIhi
  nlinarith

#print axioms rectangle_vertical_eq
#print axioms rectangle_vertical_sup_le

end LambertDigits.PrimeInputs
