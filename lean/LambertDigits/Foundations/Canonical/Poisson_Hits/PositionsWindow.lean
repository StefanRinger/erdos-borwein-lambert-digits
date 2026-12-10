import LambertDigits.Poisson.Hits.PositionsComplex
import LambertDigits.Poisson.Hits.WindowJensen
import LambertDigits.Poisson.Hits.CountMinus
import LambertDigits.Foundations.Canonical.Poisson_Hits.Undilation

/-!
# Absolute position comparison for each d before taking the full mean

For each d, the normalized window-start sum is compared with the dyadic
scale mean. All test and rounding costs are uniform.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def positionsErrorFull (Y : ℝ) : ℝ :=
  8 * ((Q Y : ℝ) + D Y) / N Y + (1 + 2 * (ell Y : ℝ)) / Y

theorem positions_error_full_tendsto : Tendsto positionsErrorFull atTop (𝓝 0) := by
  have h := (position_error_tendsto.const_mul 2).add
    (tendsto_inv_atTop_zero.add (ell_div_Y_tendsto.const_mul 2))
  have he : (fun Y => positionsErrorFull Y) =
      (fun Y => 2 * (4 * ((Q Y : ℝ) + D Y) / N Y) + (Y⁻¹ + 2 * ((ell Y : ℝ) / Y))) := by
    funext Y
    unfold positionsErrorFull
    ring
  change Tendsto (fun Y => positionsErrorFull Y) atTop (𝓝 0)
  rw [he]
  simpa only [mul_zero, add_zero] using h

def sourcesStartMeanC (Y : ℝ) (R : ℕ) (a : ℕ → ℂ) (d : ℕ) : ℂ :=
  (∑ x : {x // x ∈ Ioc (x0 Y) (ell Y - R)},
    ∑ n ∈ probe Y, (totalWeight Y n : ℂ) * a (coverIndex d n + x.val)) /
      ((ell Y - R - x0 Y : ℕ) : ℂ)

theorem sources_start_mean_c_near (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hN : 2 * (Q Y : ℝ) ≤ N Y)
    (R : ℕ) (hX : x0 Y < ell Y - R)
    {d : ℕ} (hd : 0 < d) (hdD : d ≤ D Y) :
    ‖sourcesStartMeanC Y R a d - LambertDigits.Digits.Laws.scaleMean a (N Y / d)‖ ≤
      positionsErrorFull Y := by
  let X := {x // x ∈ Ioc (x0 Y) (ell Y - R)}
  have hc : 0 < Fintype.card X := by
    simpa only [X, Fintype.card_coe, Nat.card_Ioc] using Nat.sub_pos_of_lt hX
  have hx (x : X) : x.val ≤ ell Y := (mem_Ioc.mp x.property).2.trans (Nat.sub_le _ _)
  have hpoint (x : X) :
      ‖(∑ n ∈ probe Y, (totalWeight Y n : ℂ) * a (coverIndex d n + x.val)) -
        LambertDigits.Digits.Laws.scaleMean a (N Y / d)‖ ≤ positionsErrorFull Y := by
    apply (norm_sampleShift_sub_scaleMean_le a ha hY hN hd hdD x.val).trans
    unfold positionsErrorFull
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (by linarith)
    have hxr : (x.val : ℝ) ≤ ell Y := by exact_mod_cast hx x
    linarith
  have hj := norm_finite_mean_sub_le hc
    (fun x : X => ∑ n ∈ probe Y,
      (totalWeight Y n : ℂ) * a (coverIndex d n + x.val))
    (LambertDigits.Digits.Laws.scaleMean a (N Y / d))
  have hs : (∑ x : X,
      ‖(∑ n ∈ probe Y, (totalWeight Y n : ℂ) * a (coverIndex d n + x.val)) -
        LambertDigits.Digits.Laws.scaleMean a (N Y / d)‖) / (Fintype.card X : ℝ) ≤
      positionsErrorFull Y := by
    apply (div_le_iff₀ (by exact_mod_cast hc : (0 : ℝ) < Fintype.card X)).mpr
    calc
      _ ≤ ∑ _x : X, positionsErrorFull Y := sum_le_sum (fun x _ => hpoint x)
      _ = _ := by simp [mul_comm]
  simpa only [sourcesStartMeanC, X, Fintype.card_coe, Nat.card_Ioc] using hj.trans hs

theorem kernel_dilation_family_eq_words (Y : ℝ) :
    LambertDigits.Probability.dilationFamily (D Y) (1 / 2) = words Y (1 / 2) := by
  rw [words, dilations_eq_ioc (D Y) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  rfl

theorem kernel_dilation_error_eq (a : ℕ → ℂ) {Y : ℝ} (hY : 0 ≤ Y) (b : ℂ) :
    LambertDigits.Probability.dilationError a (D Y) Y b =
      (∑ d : {d // d ∈ words Y (1 / 2)},
        ‖LambertDigits.Digits.Laws.scaleMean a (N Y / d.val) - b‖) / M Y (1 / 2) := by
  rw [LambertDigits.Probability.dilationError, kernel_dilation_family_eq_words]
  simp only [M, N]
  congr 1
  rw [show (∑ d ∈ words Y (1 / 2), ‖LambertDigits.Probability.scalesMean a ((D Y : ℝ) * Y / d) - b‖) =
      ∑ d : {d // d ∈ words Y (1 / 2)}, ‖LambertDigits.Probability.scalesMean a ((D Y : ℝ) * Y / d.val) - b‖ from
    (sum_coe_sort (words Y (1 / 2)) (fun d => ‖LambertDigits.Probability.scalesMean a ((D Y : ℝ) * Y / d) - b‖)).symm]
  apply sum_congr rfl
  intro d hd
  rw [kernel_scales_mean_eq_digits a (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hY)
    (Nat.cast_nonneg _))]

/-- Separate source-position comparison for every d, then full absolute mean. -/
theorem dilation_error_le_sources_start_error (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hN : 2 * (Q Y : ℝ) ≤ N Y)
    (R : ℕ) (hX : x0 Y < ell Y - R) (b : ℂ) :
    LambertDigits.Probability.dilationError a (D Y) Y b ≤
      (∑ d : {d // d ∈ words Y (1 / 2)},
        ‖sourcesStartMeanC Y R a d.val - b‖) / M Y (1 / 2) + positionsErrorFull Y := by
  rw [kernel_dilation_error_eq a (by linarith)]
  have hM : (M Y (1 / 2) : ℝ) ≠ 0 := by
    exact_mod_cast (M_pos Y (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).ne'
  calc
    _ ≤ (∑ d : {d // d ∈ words Y (1 / 2)},
        (‖sourcesStartMeanC Y R a d.val - b‖ + positionsErrorFull Y)) / M Y (1 / 2) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro d _
      have hp := sources_start_mean_c_near a ha hY hN R hX
        (dilations_pos d.property) (dilations_le d.property)
      have ht := norm_sub_le_norm_sub_add_norm_sub
        (LambertDigits.Digits.Laws.scaleMean a (N Y / d.val)) (sourcesStartMeanC Y R a d.val) b
      rw [norm_sub_rev] at hp
      linarith
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
        add_div]
      change _ + (M Y (1 / 2) : ℝ) * positionsErrorFull Y / M Y (1 / 2) = _
      rw [mul_div_cancel_left₀ _ hM]

#print axioms positions_error_full_tendsto
#print axioms sources_start_mean_c_near
#print axioms dilation_error_le_sources_start_error

end LambertDigits.Poisson.Hits
