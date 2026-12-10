import LambertDigits.PrimeInputs.LargeHeightContourBounds
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightLogL
import LambertDigits.PrimeInputs.LargeHeightMellinTail

/-!
# Embedding the Mellin contour in the global logarithm domain

The outer parameter X and both functions remain fixed. The finite
right-hand contour is identified with the original Mellin integrand,
including the sign −it.
-/

noncomputable section
open Complex Set

namespace LambertDigits.PrimeInputs

def largeHeightContour (X : ℝ) : Set ℂ :=
  complexRectangle (-(largeHeightWidth X / 8)) (1 / Real.log X)
    (4 * LambertDigits.Collision.lambda X)

def shiftedLog (F : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  F (1 - (t : ℂ) * Complex.I + z)

theorem mem_large_height_contour_iff {X : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) {z : ℂ} :
    z ∈ largeHeightContour X ↔
      -(largeHeightWidth X / 8) ≤ z.re ∧ z.re ≤ 1 / Real.log X ∧
        |z.im| ≤ 4 * LambertDigits.Collision.lambda X := by
  have hδ := large_height_width_pos hX hl
  have hL := Real.log_pos hX
  have hb : 0 < 1 / Real.log X := by positivity
  have hab : -(largeHeightWidth X / 8) ≤ 1 / Real.log X := by linarith
  have hT : -(4 * LambertDigits.Collision.lambda X) ≤ 4 * LambertDigits.Collision.lambda X := by linarith
  simp only [largeHeightContour, complexRectangle, Complex.mem_reProdIm,
    uIcc_of_le hab, uIcc_of_le hT, mem_Icc]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨h₁, h₂, abs_le.mpr h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, h₂⟩, abs_le.mp h₃⟩

theorem large_height_contour_shift_bounds {X t : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) {z : ℂ} (hz : z ∈ largeHeightContour X) :
    1 - largeHeightWidth X / 8 ≤ (1 - (t : ℂ) * Complex.I + z).re ∧
      |(1 - (t : ℂ) * Complex.I + z).im + t| ≤ 4 * LambertDigits.Collision.lambda X := by
  have hh := (mem_large_height_contour_iff hX hl).mp hz
  have hre : (1 - (t : ℂ) * Complex.I + z).re = 1 + z.re := by simp
  have him : (1 - (t : ℂ) * Complex.I + z).im + t = z.im := by simp
  rw [hre, him]
  exact ⟨by linarith [hh.1], hh.2.2⟩

theorem large_height_contour_maps_to {X t : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) :
    MapsTo (fun z : ℂ => 1 - (t : ℂ) * Complex.I + z)
      (largeHeightContour X) (logLRegion X t) := by
  intro z hz
  have hh := large_height_contour_shift_bounds (t := t) hX hl hz
  have hδ := large_height_width_pos hX hl
  apply mem_logLRegion_iff.mpr
  constructor <;> linarith

theorem shifted_log_differentiable_on {X t : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (logLRegion X t)) :
    DifferentiableOn ℂ (shiftedLog F t) (largeHeightContour X) := by
  exact hF.comp (by fun_prop : DifferentiableOn ℂ
    (fun z : ℂ => 1 - (t : ℂ) * Complex.I + z) (largeHeightContour X))
      (large_height_contour_maps_to hX hl)

theorem contour_kernel_right_eq_mellin_block_integrand {X t Y₀ Y₁ : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {F : ℂ → ℂ}
    (hRight : EqOn F (eulerLog χ) (logLRegion X t ∩ {s : ℂ | 1 < s.re}))
    {y : ℝ} (hy : |y| ≤ 4 * LambertDigits.Collision.lambda X) :
    contourKernel (shiftedLog F t) Y₀ Y₁
      (((1 / Real.log X : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      mellinBlockIntegrand χ t (1 / Real.log X) Y₀ Y₁ y := by
  have hL := Real.log_pos hX
  have hb : 0 < 1 / Real.log X := by positivity
  have hδ := large_height_width_pos hX hl
  let z : ℂ := (((1 / Real.log X : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have hz : z ∈ largeHeightContour X := by
    apply (mem_large_height_contour_iff hX hl).mpr
    dsimp [z]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    exact ⟨by linarith, le_rfl, hy⟩
  have hz0 : z ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    have hzre : z.re = 1 / Real.log X := by simp [z]
    rw [hzre, Complex.zero_re] at hh
    linarith
  have hsU := large_height_contour_maps_to (t := t) hX hl hz
  have hsone : 1 < (1 - (t : ℂ) * Complex.I + z).re := by
    simpa [z] using hb
  have hFz := hRight ⟨hsU, hsone⟩
  change contourKernel (shiftedLog F t) Y₀ Y₁ z = _
  rw [contour_kernel_eq hY₀ hY₁ hz0, shiftedLog, hFz]
  unfold mellinBlockIntegrand
  change ((Y₁ : ℂ) ^ z - (Y₀ : ℂ) ^ z) * Complex.Gamma z *
      eulerLog χ (1 - (t : ℂ) * Complex.I + z) =
    ((Y₁ : ℂ) ^ z - (Y₀ : ℂ) ^ z) * Complex.Gamma z *
      eulerLog χ (1 + z - (t : ℂ) * Complex.I)
  congr 2
  ring

/-- Exact identification of the finite right-boundary integral. -/
theorem contour_integral_right_eq_mellin_block_integral {X t Y₀ Y₁ : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {F : ℂ → ℂ}
    (hRight : EqOn F (eulerLog χ) (logLRegion X t ∩ {s : ℂ | 1 < s.re})) :
    (∫ y : ℝ in -(4 * LambertDigits.Collision.lambda X)..4 * LambertDigits.Collision.lambda X,
      contourKernel (shiftedLog F t) Y₀ Y₁
        (((1 / Real.log X : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
    (∫ y : ℝ in -(4 * LambertDigits.Collision.lambda X)..4 * LambertDigits.Collision.lambda X,
      mellinBlockIntegrand χ t (1 / Real.log X) Y₀ Y₁ y) := by
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (by linarith : -(4 * LambertDigits.Collision.lambda X) ≤ 4 * LambertDigits.Collision.lambda X)] at hy
  exact contour_kernel_right_eq_mellin_block_integrand hX hl hY₀ hY₁ χ hRight (abs_le.mpr hy)

#print axioms large_height_contour_maps_to
#print axioms contour_integral_right_eq_mellin_block_integral

end LambertDigits.PrimeInputs
