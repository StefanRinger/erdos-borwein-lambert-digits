import LambertDigits.Transcendence.LinearForms.HermiteNorms

/-!
# Interpolation norm from the actual Taylor contours

Only finite summation of the established local circle bounds and the
maximum principle for the explicitly constructed polynomial.
-/

noncomputable section

open scoped BigOperators
open Complex Polynomial Metric Set

namespace LambertDigits.Transcendence.LinearForms

/-- A safe target point satisfies a quantitative interpolation bound. -/
theorem hermite_interpolation_bound_at {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (hainj : Function.Injective a) (h : ℕ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, a i ∈ ball (0 : ℂ) R)
    (hsep : ∀ i j, j ≠ i → a j ∉ closedBall (a i) (1 / 2 : ℝ))
    {δ B D N : ℝ} (hδ : 0 ≤ δ) (hB : 0 < B) (hD : 0 < D)
    (hjet : ∀ i, ∀ m < h, ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m f (a i)‖ ≤ δ)
    (z : ℂ) (hz : ∀ i, z ∉ closedBall (a i) (1 / 2 : ℝ))
    (hQ : ∀ i, ∀ w ∈ sphere (a i) (1 / 2 : ℝ),
      B ≤ ‖(hermiteNodePolynomial a h).eval w‖)
    (hd : ∀ i, ∀ w ∈ sphere (a i) (1 / 2 : ℝ), D ≤ ‖w - z‖)
    (hQz : ‖(hermiteNodePolynomial a h).eval z‖ ≤ N) :
    ‖(hermiteInterpolationPolynomial (hermiteNodePolynomial a h) f R).eval z‖ ≤
      (Fintype.card ι : ℝ) * N * δ / (B * D) := by
  rw [hermite_polynomial_eq_sum_taylor a hainj h hf hR ha
    (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) hsep z]
  calc
    _ ≤ ∑ i, ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(a i, 1 / 2), hermiteTaylor f (a i) h w *
          hermiteDifferenceKernel (hermiteNodePolynomial a h) w z /
            (hermiteNodePolynomial a h).eval w‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, N * δ / (B * D) := by
      apply Finset.sum_le_sum
      intro i _
      have ht : ∀ w ∈ sphere (a i) (1 / 2 : ℝ), ‖hermiteTaylor f (a i) h w‖ ≤ 2 * δ := by
        intro w hw
        apply hermiteTaylor_bound f (a i) h hδ (hjet i)
        exact (mem_sphere_iff_norm.mp hw).le
      have hb := hermite_local_kernel_bound (hermiteNodePolynomial a h)
        (hermiteTaylor_differentiable f (a i) h) (a i) z
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (mul_nonneg (by norm_num) hδ)
        hB hD (hz i) ht (hQ i) (hd i) hQz
      calc
        _ ≤ N * (1 / 2 : ℝ) * (2 * δ) / (B * D) := hb
        _ = _ := by ring
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The safe boundary bound holds on the whole target sphere by the maximum principle. -/
theorem hermite_interpolation_bound_closedBall {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (hainj : Function.Injective a) (h : ℕ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, a i ∈ ball (0 : ℂ) R)
    (hsep : ∀ i j, j ≠ i → a j ∉ closedBall (a i) (1 / 2 : ℝ))
    {δ B D N r : ℝ} (hδ : 0 ≤ δ) (hB : 0 < B) (hD : 0 < D) (hr : 0 < r)
    (hjet : ∀ i, ∀ m < h, ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m f (a i)‖ ≤ δ)
    (hz : ∀ z : ℂ, ‖z‖ = r → ∀ i, z ∉ closedBall (a i) (1 / 2 : ℝ))
    (hQ : ∀ i, ∀ w ∈ sphere (a i) (1 / 2 : ℝ),
      B ≤ ‖(hermiteNodePolynomial a h).eval w‖)
    (hd : ∀ z : ℂ, ‖z‖ = r → ∀ i, ∀ w ∈ sphere (a i) (1 / 2 : ℝ), D ≤ ‖w - z‖)
    (hQz : ∀ z : ℂ, ‖z‖ = r → ‖(hermiteNodePolynomial a h).eval z‖ ≤ N)
    {z : ℂ} (hznorm : ‖z‖ ≤ r) :
    ‖(hermiteInterpolationPolynomial (hermiteNodePolynomial a h) f R).eval z‖ ≤
      (Fintype.card ι : ℝ) * N * δ / (B * D) := by
  apply hermite_polynomial_bound_closedBall _ hr _ hznorm
  intro w hw
  exact hermite_interpolation_bound_at a hainj h hf hR ha hsep hδ hB hD
    hjet w (hz w hw) hQ (hd w hw) (hQz w hw)

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermite_interpolation_bound_at
#print axioms LambertDigits.Transcendence.LinearForms.hermite_interpolation_bound_closedBall
