import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Derivative form of the real Carathéodory bound

The zero-free remainder in Landau's lemma requires the derivative of
a normalized holomorphic logarithm. The Schwarz transformation gives
the sharp constant `2` directly at the center.
-/

noncomputable section
open Complex Metric Set

namespace LambertDigits.Primes.ShortSums

/-- An upper bound for the real part controls the derivative at the center. -/
theorem norm_deriv_le_of_re_le {F : ℂ → ℂ} {M R : ℝ}
    (hM : 0 < M) (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (ball 0 R))
    (hRe : ∀ z ∈ ball 0 R, (F z).re ≤ M) (h₀ : F 0 = 0) :
    ‖deriv F 0‖ ≤ 2 * M / R := by
  let G : ℂ → ℂ := fun z => F z / (2 * (M : ℂ) - F z)
  have hdenom : ∀ z ∈ ball 0 R, 2 * (M : ℂ) - F z ≠ 0 := by
    intro z hz h
    have h' := congrArg Complex.re (sub_eq_zero.mp h)
    simp at h'
    linarith [hRe z hz]
  have hG : DifferentiableOn ℂ G (ball 0 R) := hF.div (hF.const_sub _) hdenom
  have hG₀ : G 0 = 0 := by simp [G, h₀]
  have hGmap : MapsTo G (ball 0 R) (closedBall (G 0) 1) := by
    intro z hz
    simp only [hG₀, mem_closedBall, dist_zero_right, G, norm_div]
    have hnorm : ‖F z‖ ≤ ‖2 * (M : ℂ) - F z‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simp
      nlinarith [hRe z hz]
    exact div_le_one_of_le₀ hnorm (norm_nonneg _)
  have hGbound := Complex.norm_deriv_le_div_of_mapsTo_ball hG hGmap hR
  have hF₀ := hF.differentiableAt (ball_mem_nhds 0 hR)
  have hGderiv : deriv G 0 = deriv F 0 / (2 * (M : ℂ)) := by
    dsimp [G]
    rw [deriv_fun_div hF₀ (hF₀.const_sub _) (hdenom 0 (mem_ball_self hR))]
    simp only [h₀, sub_zero, zero_mul, sub_zero]
    field_simp
  rw [hGderiv, norm_div, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hM] at hGbound
  exact (div_le_iff₀ (by positivity : 0 < 2 * M)).mp hGbound |>.trans_eq (by ring)

#print axioms norm_deriv_le_of_re_le

end LambertDigits.Primes.ShortSums
