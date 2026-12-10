import LambertDigits.PrimeInputs.LargeHeightKernel
import LambertDigits.PrimeInputs.LargeHeightGamma
import LambertDigits.PrimeInputs.LargeHeightContourFoundations

/-!
# Uniform majorants on the three shifted contour boundaries

These statements are independent of L-functions. Their inputs are
holomorphy and a common norm bound for the shifted logarithm function G
on the finite rectangle.
-/

noncomputable section
open Complex Set

namespace LambertDigits.PrimeInputs

def contourKernel (G : ℂ → ℂ) (Y₀ Y₁ : ℝ) (z : ℂ) : ℂ :=
  gammaWeightDifference Y₀ Y₁ z * G z

theorem contour_kernel_eq {G : ℂ → ℂ} {Y₀ Y₁ : ℝ} (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁)
    {z : ℂ} (hz : z ≠ 0) :
    contourKernel G Y₀ Y₁ z =
      ((Y₁ : ℂ) ^ z - (Y₀ : ℂ) ^ z) * Complex.Gamma z * G z := by
  rw [contourKernel, gamma_weight_difference_eq_cpow hY₀ hY₁ hz]
  ring

theorem contour_kernel_differentiable_on {G : ℂ → ℂ} {a b T Y₀ Y₁ : ℝ}
    (hab : a ≤ b) (ha : -1 < a)
    (hG : DifferentiableOn ℂ G (complexRectangle a b T)) :
    DifferentiableOn ℂ (contourKernel G Y₀ Y₁) (complexRectangle a b T) := by
  intro z hz
  have hzre : a ≤ z.re := by
    have hh := (Complex.mem_reProdIm.mp hz).1
    rw [uIcc_of_le hab] at hh
    exact hh.1
  exact ((gamma_weight_difference_differentiable_at Y₀ Y₁ (ha.trans_le hzre)).differentiableWithinAt).mul
    (hG z hz)

theorem norm_power_difference_left_le {Y₀ Y₁ : ℝ} (hY₀ : 0 < Y₀) (hY : Y₀ ≤ Y₁)
    {z : ℂ} (hz : z.re ≤ 0) :
    ‖powerDifference Y₀ Y₁ z‖ ≤ 2 * Y₀ ^ z.re := by
  have hY₁ := hY₀.trans_le hY
  rw [power_difference_eq_cpow hY₀ hY₁]
  have hD := norm_sub_le ((Y₁ : ℂ) ^ z) ((Y₀ : ℂ) ^ z)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hY₁,
    Complex.norm_cpow_eq_rpow_re_of_pos hY₀] at hD
  have hpow := Real.rpow_le_rpow_of_nonpos hY₀ hY hz
  linarith

theorem norm_power_difference_upper_le {Y₀ Y₁ b : ℝ}
    (hY₀ : 1 ≤ Y₀) (hY₁ : 1 ≤ Y₁) {z : ℂ} (hz : z.re ≤ b) :
    ‖powerDifference Y₀ Y₁ z‖ ≤ Y₀ ^ b + Y₁ ^ b := by
  have hY₀pos := lt_of_lt_of_le zero_lt_one hY₀
  have hY₁pos := lt_of_lt_of_le zero_lt_one hY₁
  rw [power_difference_eq_cpow hY₀pos hY₁pos]
  have hD := norm_sub_le ((Y₁ : ℂ) ^ z) ((Y₀ : ℂ) ^ z)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hY₁pos,
    Complex.norm_cpow_eq_rpow_re_of_pos hY₀pos] at hD
  have hp₀ := Real.rpow_le_rpow_of_exponent_le hY₀ hz
  have hp₁ := Real.rpow_le_rpow_of_exponent_le hY₁ hz
  linarith

/-- The Gamma product bound suffices for the entire finite left side. -/
theorem norm_Gamma_left_le {C a T y : ℝ} (hC : 0 < C)
    (hprod : ∀ σ v : ℝ, -(1 / 8 : ℝ) ≤ σ → σ ≤ 1 →
      ‖(σ : ℂ) + (v : ℂ) * Complex.I‖ *
        ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          C * (1 + |v|) ^ (2 : ℕ) * Real.exp (-Real.pi * |v| / 2))
    (haLo : -(1 / 8 : ℝ) ≤ a) (ha : a < 0) (hT : 0 ≤ T) (hy : |y| ≤ T) :
    ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      C * (1 + T) ^ (2 : ℕ) / (-a) := by
  have hGamma := hprod a y haLo (by linarith)
  have hnorm : -a ≤ ‖(a : ℂ) + (y : ℂ) * Complex.I‖ := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, abs_of_neg ha]
      using Complex.abs_re_le_norm ((a : ℂ) + (y : ℂ) * Complex.I)
  have hpow : (1 + |y|) ^ (2 : ℕ) ≤ (1 + T) ^ (2 : ℕ) := by
    nlinarith [abs_nonneg y]
  have hexp : Real.exp (-Real.pi * |y| / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [Real.pi_pos, abs_nonneg y]
  have hupper : ‖(a : ℂ) + (y : ℂ) * Complex.I‖ *
      ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + T) ^ (2 : ℕ) := by
    refine hGamma.trans ?_
    calc
      _ ≤ C * (1 + |y|) ^ (2 : ℕ) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ C * (1 + T) ^ (2 : ℕ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hC.le
  apply (le_div_iff₀ (by linarith : 0 < -a)).mpr
  have hsmall := mul_le_mul_of_nonneg_right hnorm
    (norm_nonneg (Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)))
  nlinarith

/-- On the horizontal sides |Im z|=T≥1, so division by z costs
at most factor 1. -/
theorem norm_Gamma_horizontal_le {C σ y T : ℝ}
    (hprod : ∀ a v : ℝ, -(1 / 8 : ℝ) ≤ a → a ≤ 1 →
      ‖(a : ℂ) + (v : ℂ) * Complex.I‖ *
        ‖Complex.Gamma ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          C * (1 + |v|) ^ (2 : ℕ) * Real.exp (-Real.pi * |v| / 2))
    (hσLo : -(1 / 8 : ℝ) ≤ σ) (hσHi : σ ≤ 1) (hT : 1 ≤ T) (hy : |y| = T) :
    ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      C * (1 + T) ^ (2 : ℕ) * Real.exp (-Real.pi * T / 2) := by
  have hnorm : 1 ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ := by
    have hh := Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
    have hh' : T ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add, hy] using hh
    exact hT.trans hh'
  have hGamma := hprod σ y hσLo hσHi
  rw [hy] at hGamma
  calc
    _ = 1 * ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by rw [one_mul]
    _ ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ *
        ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ _ := hGamma

/-- One absolute Gamma constant controls the shifted finite contour.
Every dependence on width, height and endpoints is visible on the right. -/
theorem exists_contour_integral_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b T M Y₀ Y₁ : ℝ) (G : ℂ → ℂ),
      -(1 / 8 : ℝ) ≤ a → a < 0 → 0 < b → b ≤ 1 → 1 ≤ T →
      0 ≤ M → 1 ≤ Y₀ → Y₀ ≤ Y₁ →
      DifferentiableOn ℂ G (complexRectangle a b T) →
      (∀ z ∈ complexRectangle a b T, ‖G z‖ ≤ M) →
      ‖∫ y : ℝ in -T..T, contourKernel G Y₀ Y₁ ((b : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        2 * T * ((C * (1 + T) ^ (2 : ℕ) / (-a)) * (2 * Y₀ ^ a) * M) +
          2 * (b - a) * (C * (1 + T) ^ (2 : ℕ) * Real.exp (-Real.pi * T / 2) *
            (Y₀ ^ b + Y₁ ^ b) * M) := by
  obtain ⟨C, hC, hprod⟩ := exists_Gamma_strip_product_bound
  refine ⟨C, hC, ?_⟩
  intro a b T M Y₀ Y₁ G haLo ha hb hbHi hT hM hY₀ hY hG hNorm
  have hab : a ≤ b := by linarith
  have hna : 0 < -a := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hTT : -T ≤ T := by linarith
  have hY₀pos : 0 < Y₀ := by linarith
  have hY₁ : 1 ≤ Y₁ := hY₀.trans hY
  have hY₁pos : 0 < Y₁ := by linarith
  have hmem (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc (-T) T) :
      (x : ℂ) + (y : ℂ) * Complex.I ∈ complexRectangle a b T := by
    simpa [complexRectangle, Complex.mem_reProdIm, uIcc_of_le hab, uIcc_of_le hTT] using
      And.intro hx hy
  have hV : ∀ y ∈ Icc (-T) T,
      ‖contourKernel G Y₀ Y₁ ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (C * (1 + T) ^ (2 : ℕ) / (-a)) * (2 * Y₀ ^ a) * M := by
    intro y hy
    have hz : (a : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
      intro hz
      have hh := congrArg Complex.re hz
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hh
      linarith
    have hGamma := norm_Gamma_left_le hC hprod haLo ha hT0 (abs_le.mpr hy)
    have hD : ‖powerDifference Y₀ Y₁ ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * Y₀ ^ a := by
      simpa using norm_power_difference_left_le hY₀pos hY
        (show ((a : ℂ) + (y : ℂ) * Complex.I).re ≤ 0 by simpa using ha.le)
    have hGz := hNorm _ (hmem a y ⟨le_rfl, hab⟩ hy)
    rw [contourKernel, gamma_weight_difference_eq hz, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hGamma hD (norm_nonneg _) (by positivity))
      hGz (norm_nonneg _) (by positivity)
  have hH : ∀ x ∈ Icc a b, ∀ y : ℝ, |y| = T →
      ‖contourKernel G Y₀ Y₁ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * (1 + T) ^ (2 : ℕ) * Real.exp (-Real.pi * T / 2) * (Y₀ ^ b + Y₁ ^ b) * M := by
    intro x hx y hy
    have hz : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
      intro hz
      have hh := congrArg Complex.im hz
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add, Complex.zero_im] at hh
      rw [hh, abs_zero] at hy
      linarith
    have hGamma := norm_Gamma_horizontal_le hprod (haLo.trans hx.1) (hx.2.trans hbHi) hT hy
    have hD : ‖powerDifference Y₀ Y₁ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Y₀ ^ b + Y₁ ^ b := by
      simpa using norm_power_difference_upper_le hY₀ hY₁
        (show ((x : ℂ) + (y : ℂ) * Complex.I).re ≤ b by simpa using hx.2)
    have hGz := hNorm _ (hmem x y hx (abs_le.mp hy.le))
    rw [contourKernel, gamma_weight_difference_eq hz, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hGamma hD (norm_nonneg _) (by positivity))
      hGz (norm_nonneg _) (by positivity)
  apply rectangle_vertical_sup_le (contourKernel G Y₀ Y₁) hab hT0
    (contour_kernel_differentiable_on hab (by linarith) hG) hV
  · intro x hx
    have hh := hH x hx (-T) (by rw [abs_neg, abs_of_nonneg hT0])
    simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hh
  · intro x hx
    exact hH x hx T (abs_of_nonneg hT0)

#print axioms exists_contour_integral_majorant

#print axioms norm_Gamma_left_le
#print axioms norm_Gamma_horizontal_le

end LambertDigits.PrimeInputs
