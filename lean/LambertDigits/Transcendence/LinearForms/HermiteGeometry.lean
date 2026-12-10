import LambertDigits.Transcendence.LinearForms.HermiteJetContour
import LambertDigits.Transcendence.LinearForms.HermiteNode

/-! # The concrete geometry of all Hermite contours

The nodes, radii, and all polynomial evaluations are concrete. This module uses no analytic extrapolation assumption.
-/

noncomputable section

open scoped BigOperators
open Metric

namespace LambertDigits.Transcendence.LinearForms

def hermiteOddNodes (ρ : ℕ) (i : Fin (ρ / 2)) : ℂ :=
  ((2 * (i : ℕ) + 1 : ℕ) : ℂ)

theorem hermite_half_count_bounds (ρ : ℕ) (hρ : 2 ≤ ρ) :
    1 ≤ ρ / 2 ∧ ρ / 2 ≤ ρ ∧ ρ ≤ 3 * (ρ / 2) := by omega

theorem hermiteOddNodes_injective (ρ : ℕ) : Function.Injective (hermiteOddNodes ρ) := by
  intro i j hij
  change ((2 * (i : ℕ) + 1 : ℕ) : ℂ) = ((2 * (j : ℕ) + 1 : ℕ) : ℂ) at hij
  have hn : 2 * (i : ℕ) + 1 = 2 * (j : ℕ) + 1 := by exact_mod_cast hij
  apply Fin.ext
  omega

theorem hermiteOddNodes_norm (ρ : ℕ) (i : Fin (ρ / 2)) :
    ‖hermiteOddNodes ρ i‖ = ((2 * (i : ℕ) + 1 : ℕ) : ℝ) :=
  Complex.norm_natCast _

theorem hermiteOddNodes_norm_le (ρ : ℕ) (i : Fin (ρ / 2)) :
    ‖hermiteOddNodes ρ i‖ ≤ (ρ : ℝ) - 1 := by
  rw [hermiteOddNodes_norm]
  have hn : (2 * (i : ℕ) + 1) + 1 ≤ ρ := by have hi := i.isLt; omega
  have hR : ((2 * (i : ℕ) + 1 : ℕ) : ℝ) + 1 ≤ ρ := by exact_mod_cast hn
  linarith

theorem hermiteOddNodes_mem_outer_ball (ρ : ℕ) (hρ : 2 ≤ ρ) (i : Fin (ρ / 2)) :
    hermiteOddNodes ρ i ∈ ball (0 : ℂ) (6 * (ρ : ℝ)) := by
  rw [mem_ball, dist_zero_right]
  have hr : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  linarith [hermiteOddNodes_norm_le ρ i]

theorem hermiteOddNodes_separated (ρ : ℕ) (i j : Fin (ρ / 2)) (hji : j ≠ i) :
    hermiteOddNodes ρ j ∉ closedBall (hermiteOddNodes ρ i) (1 / 2 : ℝ) := by
  intro hm
  have hle : ‖hermiteOddNodes ρ j - hermiteOddNodes ρ i‖ ≤ (1 / 2 : ℝ) := by
    simpa only [mem_closedBall, dist_eq_norm] using hm
  have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
  have hsep := nat_real_abs_sub_one_le (j : ℕ) (i : ℕ) hne
  change ‖((2 * (j : ℕ) + 1 : ℕ) : ℂ) - ((2 * (i : ℕ) + 1 : ℕ) : ℂ)‖ ≤ _ at hle
  rw [hermite_odd_nodes_distance] at hle
  linarith

theorem hermite_nodePolynomial_target_bound (ρ h : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 2 * (ρ : ℝ)) :
    ‖(hermiteNodePolynomial (hermiteOddNodes ρ) h).eval z‖ ≤
      (3 * (ρ : ℝ)) ^ ((ρ / 2) * h) := by
  rw [hermiteNodePolynomial_eval, norm_prod]
  simp only [norm_pow]
  have hi (i : Fin (ρ / 2)) : ‖z - hermiteOddNodes ρ i‖ ≤ 3 * (ρ : ℝ) := by
    have ht := norm_sub_le z (hermiteOddNodes ρ i)
    linarith [hermiteOddNodes_norm_le ρ i]
  calc
    _ ≤ ∏ _i : Fin (ρ / 2), (3 * (ρ : ℝ)) ^ h :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) h)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul,
      Nat.mul_comm]

theorem hermite_outer_node_distance (ρ : ℕ) (w : ℂ)
    (hw : ‖w‖ = 6 * (ρ : ℝ)) (i : Fin (ρ / 2)) :
    5 * (ρ : ℝ) ≤ ‖w - hermiteOddNodes ρ i‖ := by
  have ht := norm_sub_norm_le w (hermiteOddNodes ρ i)
  linarith [hermiteOddNodes_norm_le ρ i]

theorem hermite_nodePolynomial_outer_bound (ρ h : ℕ) (w : ℂ)
    (hw : ‖w‖ = 6 * (ρ : ℝ)) :
    (5 * (ρ : ℝ)) ^ ((ρ / 2) * h) ≤
      ‖(hermiteNodePolynomial (hermiteOddNodes ρ) h).eval w‖ := by
  rw [hermiteNodePolynomial_eval, norm_prod]
  simp only [norm_pow]
  calc
    _ = ∏ _i : Fin (ρ / 2), (5 * (ρ : ℝ)) ^ h := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, Nat.mul_comm]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => pow_le_pow_left₀ (by positivity) (hermite_outer_node_distance ρ w hw i) h)

theorem hermite_outer_target_distance (ρ : ℕ) (w z : ℂ)
    (hw : ‖w‖ = 6 * (ρ : ℝ)) (hz : ‖z‖ ≤ 2 * (ρ : ℝ)) :
    4 * (ρ : ℝ) ≤ ‖w - z‖ := by
  have ht := norm_sub_norm_le w z
  linarith

theorem hermite_outer_avoids_nodes (ρ : ℕ) (hρ : 2 ≤ ρ) (w : ℂ)
    (hw : ‖w‖ = 6 * (ρ : ℝ)) (i : Fin (ρ / 2)) : w ≠ hermiteOddNodes ρ i := by
  intro heq
  have ht := hermite_outer_node_distance ρ w hw i
  have hR : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  rw [heq, sub_self, norm_zero] at ht
  linarith

theorem hermite_nodePolynomial_outer_ne_zero (ρ h : ℕ) (hρ : 2 ≤ ρ)
    (w : ℂ) (hw : ‖w‖ = 6 * (ρ : ℝ)) :
    (hermiteNodePolynomial (hermiteOddNodes ρ) h).eval w ≠ 0 := by
  have hR : (0 : ℝ) < ρ := by exact_mod_cast (show 0 < ρ by omega)
  have ht := hermite_nodePolynomial_outer_bound ρ h w hw
  exact norm_pos_iff.mp ((pow_pos (by positivity : 0 < 5 * (ρ : ℝ)) _).trans_le ht)

theorem hermite_target_outside_small (ρ : ℕ) (z : ℂ)
    (hz : ‖z‖ = 2 * (ρ : ℝ)) (i : Fin (ρ / 2)) :
    z ∉ closedBall (hermiteOddNodes ρ i) (1 / 2 : ℝ) := by
  intro hm
  have hle : ‖z - hermiteOddNodes ρ i‖ ≤ (1 / 2 : ℝ) := by
    simpa only [mem_closedBall, dist_eq_norm] using hm
  have ht := norm_sub_norm_le z (hermiteOddNodes ρ i)
  have hR : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  linarith [hermiteOddNodes_norm_le ρ i]

theorem hermite_small_circle_norm_le (ρ : ℕ) (i : Fin (ρ / 2)) (w : ℂ)
    (hw : w ∈ sphere (hermiteOddNodes ρ i) (1 / 2 : ℝ)) :
    ‖w‖ ≤ (ρ : ℝ) - (1 / 2 : ℝ) := by
  have hw' : ‖w - hermiteOddNodes ρ i‖ = (1 / 2 : ℝ) := by
    simpa only [mem_sphere, dist_eq_norm] using hw
  have ht := norm_sub_norm_le w (hermiteOddNodes ρ i)
  linarith [hermiteOddNodes_norm_le ρ i]

theorem hermite_small_target_distance (ρ : ℕ) (z : ℂ)
    (hz : ‖z‖ = 2 * (ρ : ℝ)) (i : Fin (ρ / 2)) (w : ℂ)
    (hw : w ∈ sphere (hermiteOddNodes ρ i) (1 / 2 : ℝ)) :
    (ρ : ℝ) ≤ ‖w - z‖ := by
  have ht := norm_sub_norm_le z w
  rw [norm_sub_rev z w] at ht
  linarith [hermite_small_circle_norm_le ρ i w hw]

theorem hermite_nodePolynomial_small_bound (ρ h : ℕ) (hρ : 2 ≤ ρ)
    (i : Fin (ρ / 2)) (w : ℂ)
    (hw : w ∈ sphere (hermiteOddNodes ρ i) (1 / 2 : ℝ)) :
    (((ρ / 2 : ℕ) : ℝ) / 6) ^ ((ρ / 2) * h) ≤
      ‖(hermiteNodePolynomial (hermiteOddNodes ρ) h).eval w‖ := by
  rw [hermiteNodePolynomial_eval]
  have hw' : ‖w - ((2 * (i : ℕ) + 1 : ℕ) : ℂ)‖ = (1 / 2 : ℝ) := by
    simpa only [mem_sphere, dist_eq_norm, hermiteOddNodes] using hw
  exact hermite_small_circle_product_pow_lower_bound (ρ / 2) h
    (hermite_half_count_bounds ρ hρ).1 i w hw'

theorem hermite_nodePolynomial_small_ne_zero (ρ h : ℕ) (hρ : 2 ≤ ρ)
    (i : Fin (ρ / 2)) (w : ℂ)
    (hw : w ∈ sphere (hermiteOddNodes ρ i) (1 / 2 : ℝ)) :
    (hermiteNodePolynomial (hermiteOddNodes ρ) h).eval w ≠ 0 := by
  have hk : (0 : ℝ) < (ρ / 2 : ℕ) := by
    exact_mod_cast (show 0 < ρ / 2 from (hermite_half_count_bounds ρ hρ).1)
  have ht := hermite_nodePolynomial_small_bound ρ h hρ i w hw
  exact norm_pos_iff.mp ((pow_pos (by positivity : 0 < ((ρ / 2 : ℕ) : ℝ) / 6) _).trans_le ht)

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermite_half_count_bounds
#print axioms LambertDigits.Transcendence.LinearForms.hermiteOddNodes_injective
#print axioms LambertDigits.Transcendence.LinearForms.hermiteOddNodes_norm
#print axioms LambertDigits.Transcendence.LinearForms.hermiteOddNodes_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.hermiteOddNodes_mem_outer_ball
#print axioms LambertDigits.Transcendence.LinearForms.hermiteOddNodes_separated
#print axioms LambertDigits.Transcendence.LinearForms.hermite_nodePolynomial_target_bound
#print axioms LambertDigits.Transcendence.LinearForms.hermite_outer_node_distance
#print axioms LambertDigits.Transcendence.LinearForms.hermite_nodePolynomial_outer_bound
#print axioms LambertDigits.Transcendence.LinearForms.hermite_outer_target_distance
#print axioms LambertDigits.Transcendence.LinearForms.hermite_outer_avoids_nodes
#print axioms LambertDigits.Transcendence.LinearForms.hermite_nodePolynomial_outer_ne_zero
#print axioms LambertDigits.Transcendence.LinearForms.hermite_target_outside_small
#print axioms LambertDigits.Transcendence.LinearForms.hermite_small_circle_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.hermite_small_target_distance
#print axioms LambertDigits.Transcendence.LinearForms.hermite_nodePolynomial_small_bound
#print axioms LambertDigits.Transcendence.LinearForms.hermite_nodePolynomial_small_ne_zero
