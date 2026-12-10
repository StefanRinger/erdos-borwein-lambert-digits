import LambertDigits.Transcendence.LinearForms.HermiteBound
import LambertDigits.Transcendence.LinearForms.HermiteConstants
import LambertDigits.Transcendence.LinearForms.HermiteGeometry

/-!
# Independent quantitative Hermite inequality on the odd lattice

The small-circle estimate is carried out only on the safe target sphere;
the polynomial interpolation part is then extended to the entire disk
using the already established maximum principle.
-/

noncomputable section

open scoped BigOperators
open Complex Polynomial Metric Set

namespace LambertDigits.Transcendence.LinearForms

/-- The independent Hermite inequality, with the stronger constant one on the jet term. -/
theorem hermite_odd_grid_bound_strong (ρ h : ℕ) (hρ : 2 ≤ ρ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (houter : ∀ w : ℂ, ‖w‖ ≤ 6 * (ρ : ℝ) → ‖f w‖ ≤ A)
    (hjet : ∀ i : Fin (ρ / 2), ∀ m < h,
      ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m f (hermiteOddNodes ρ i)‖ ≤ δ)
    {z : ℂ} (hz : ‖z‖ ≤ 2 * (ρ : ℝ)) :
    ‖f z‖ ≤ 2 * A * (2 / 3 : ℝ) ^ ((ρ / 2) * h) +
      (54 : ℝ) ^ ((ρ / 2) * h) * δ := by
  let Q := hermiteNodePolynomial (hermiteOddNodes ρ) h
  let n := (ρ / 2) * h
  have hρpos : (0 : ℝ) < ρ := by exact_mod_cast (show 0 < ρ by omega)
  have hkpos : (0 : ℝ) < (ρ / 2 : ℕ) := by exact_mod_cast (show 0 < ρ / 2 by omega)
  have hkρ : ((ρ / 2 : ℕ) : ℝ) ≤ ρ := by exact_mod_cast Nat.div_le_self ρ 2
  have hρk : (ρ : ℝ) ≤ 3 * ((ρ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show ρ ≤ 3 * (ρ / 2) by omega)
  have hBs : (0 : ℝ) < (((ρ / 2 : ℕ) : ℝ) / 6) ^ n := pow_pos (by positivity) n
  have hBo : (0 : ℝ) < (5 * (ρ : ℝ)) ^ n := pow_pos (by positivity) n
  have htarget (w : ℂ) (hw : ‖w‖ ≤ 2 * (ρ : ℝ)) : ‖Q.eval w‖ ≤ (3 * (ρ : ℝ)) ^ n := by
    exact hermite_nodePolynomial_target_bound ρ h w hw
  have hbig (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (6 * (ρ : ℝ))) :
      (5 * (ρ : ℝ)) ^ n ≤ ‖Q.eval w‖ := by
    apply hermite_nodePolynomial_outer_bound ρ h w
    simpa only [mem_sphere, dist_zero_right] using hw
  have hQne : ∀ w ∈ sphere (0 : ℂ) (6 * (ρ : ℝ)), Q.eval w ≠ 0 := by
    intro w hw
    exact norm_ne_zero_iff.mp (ne_of_gt (hBo.trans_le (hbig w hw)))
  have hp : ‖(hermiteInterpolationPolynomial Q f (6 * (ρ : ℝ))).eval z‖ ≤
      (((ρ / 2 : ℕ) : ℝ) * (3 * (ρ : ℝ)) ^ n * δ) /
        ((((ρ / 2 : ℕ) : ℝ) / 6) ^ n * (ρ : ℝ)) := by
    have hh := hermite_interpolation_bound_closedBall
      (hermiteOddNodes ρ) (hermiteOddNodes_injective ρ) h hf
      (by positivity : (0 : ℝ) ≤ 6 * ρ)
      (hermiteOddNodes_mem_outer_ball ρ hρ)
      (hermiteOddNodes_separated ρ)
      hδ hBs hρpos (by positivity : (0 : ℝ) < 2 * ρ) hjet
      (fun w hw i => hermite_target_outside_small ρ w hw i)
      (fun i w hw => hermite_nodePolynomial_small_bound ρ h hρ i w hw)
      (fun w hw i u hu => hermite_small_target_distance ρ w hw i u hu)
      (fun w hw => htarget w hw.le) hz
    simpa only [Fintype.card_fin, Q, n] using hh
  have hp54 : ‖(hermiteInterpolationPolynomial Q f (6 * (ρ : ℝ))).eval z‖ ≤
      (54 : ℝ) ^ n * δ := hp.trans
    (hermite_small_interpolation_numeric (ρ : ℝ) ((ρ / 2 : ℕ) : ℝ) δ
      hρpos hkpos hδ hkρ hρk n)
  have hr := hermite_remainder_bound Q f 0 z
    (by positivity : (0 : ℝ) ≤ 6 * ρ) hA hBo
    (by positivity : (0 : ℝ) < 4 * ρ)
    (fun w hw => houter w (by
      have heq : ‖w‖ = 6 * (ρ : ℝ) := by
        simpa only [mem_sphere, dist_zero_right] using hw
      exact heq.le))
    hbig
    (fun w hw => hermite_outer_target_distance ρ w z
      (by simpa only [mem_sphere, dist_zero_right] using hw) hz)
    (htarget z hz)
  have hr' : ‖Q.eval z * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ w in C(0, 6 * (ρ : ℝ)), f w / (Q.eval w * (w - z)))‖ ≤
        2 * A * (2 / 3 : ℝ) ^ n :=
    hr.trans (hermite_outer_remainder_numeric (ρ : ℝ) A hρpos hA n)
  have hzin : z ∈ ball (0 : ℂ) (6 * (ρ : ℝ)) := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hformula := hermite_polynomial_cauchy_formula Q f
    (by positivity : (0 : ℝ) < 6 * ρ) hf.diffContOnCl hQne hzin
  rw [hformula]
  calc
    _ ≤ ‖(hermiteInterpolationPolynomial Q f (6 * (ρ : ℝ))).eval z‖ +
        ‖Q.eval z * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ w in C(0, 6 * (ρ : ℝ)), f w / (Q.eval w * (w - z)))‖ := norm_add_le _ _
    _ ≤ (54 : ℝ) ^ n * δ + 2 * A * (2 / 3 : ℝ) ^ n := add_le_add hp54 hr'
    _ = _ := by dsimp only [n]; ring

/-- The specified Hermite target bound with reserve factor five. -/
theorem hermite_odd_grid_bound (ρ h : ℕ) (hρ : 2 ≤ ρ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (houter : ∀ w : ℂ, ‖w‖ ≤ 6 * (ρ : ℝ) → ‖f w‖ ≤ A)
    (hjet : ∀ i : Fin (ρ / 2), ∀ m < h,
      ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m f (hermiteOddNodes ρ i)‖ ≤ δ)
    {z : ℂ} (hz : ‖z‖ ≤ 2 * (ρ : ℝ)) :
    ‖f z‖ ≤ 2 * A * (2 / 3 : ℝ) ^ ((ρ / 2) * h) +
      5 * (54 : ℝ) ^ ((ρ / 2) * h) * δ := by
  apply (hermite_odd_grid_bound_strong ρ h hρ hf hA hδ houter hjet hz).trans
  have ht : 0 ≤ (54 : ℝ) ^ ((ρ / 2) * h) * δ := by positivity
  linarith

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermite_odd_grid_bound_strong
#print axioms LambertDigits.Transcendence.LinearForms.hermite_odd_grid_bound
