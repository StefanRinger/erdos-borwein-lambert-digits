import LambertDigits.Additive.Model.Definitions
import LambertDigits.Additive.Model.TameParameters
import LambertDigits.Foundations.Canonical.Poisson_Hits.PositionsWindow

/-!
# Complex C-windows and unchanged position error

The C-boundary changes only the set of window starts. Every start
is still at most ell, so the established scalar position majorant
is unchanged. For each word, the absolute value is taken before
averaging over the full half-word dilations.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

/-- The actual H_f-test at the R consecutive target integers. -/
def test_f (f : ℕ → ℕ) (R : ℕ) (theta : Fin R → ℝ) (m : ℕ) : ℂ :=
  windowVectorTest theta (fun j => H f (m + (j.val + 1)))

@[simp] theorem norm_test_f (f : ℕ → ℕ) (R : ℕ) (theta : Fin R → ℝ) (m : ℕ) :
    ‖test_f f R theta m‖ = 1 := norm_window_vector_test _ _

@[simp] theorem test_f_one (f : ℕ → ℕ) (theta : ℝ) (m : ℕ) :
    test_f f 1 (fun _ => theta) m = LambertDigits.Digits.Laws.expI (theta * H f (m + 1)) := by
  simp [test_f, windowVectorTest]

def sourcesStartMeanC (C : ℕ) (Y : ℝ) (R : ℕ) (a : ℕ → ℂ) (d : ℕ) : ℂ :=
  (∑ x : {x // x ∈ Ioc (TameParameters.x0 C Y) (ell Y - R)},
    ∑ n ∈ probe Y, (totalWeight Y n : ℂ) * a (coverIndex d n + x.val)) /
      ((ell Y - R - TameParameters.x0 C Y : ℕ) : ℂ)

theorem sources_start_mean_c_near (C : ℕ) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hN : 2 * (Q Y : ℝ) ≤ N Y)
    (R : ℕ) (hX : TameParameters.x0 C Y < ell Y - R)
    {d : ℕ} (hd : 0 < d) (hdD : d ≤ D Y) :
    ‖sourcesStartMeanC C Y R a d - LambertDigits.Digits.Laws.scaleMean a (N Y / d)‖ ≤
      positionsErrorFull Y := by
  let X := {x // x ∈ Ioc (TameParameters.x0 C Y) (ell Y - R)}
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

/-- Separate source-position comparison for every d, then full absolute mean. -/
theorem dilation_error_le_sources_start_error (C : ℕ) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hN : 2 * (Q Y : ℝ) ≤ N Y)
    (R : ℕ) (hX : TameParameters.x0 C Y < ell Y - R) (b : ℂ) :
    LambertDigits.Probability.dilationError a (D Y) Y b ≤
      (∑ d : {d // d ∈ words Y (1 / 2)},
        ‖sourcesStartMeanC C Y R a d.val - b‖) / M Y (1 / 2) + positionsErrorFull Y := by
  rw [kernel_dilation_error_eq a (by linarith)]
  have hM : (M Y (1 / 2) : ℝ) ≠ 0 := by
    exact_mod_cast (M_pos Y (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).ne'
  calc
    _ ≤ (∑ d : {d // d ∈ words Y (1 / 2)},
        (‖sourcesStartMeanC C Y R a d.val - b‖ + positionsErrorFull Y)) / M Y (1 / 2) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro d _
      have hp := sources_start_mean_c_near C a ha hY hN R hX
        (dilations_pos d.property) (dilations_le d.property)
      have ht := norm_sub_le_norm_sub_add_norm_sub
        (LambertDigits.Digits.Laws.scaleMean a (N Y / d.val)) (sourcesStartMeanC C Y R a d.val) b
      rw [norm_sub_rev] at hp
      linarith
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
        add_div]
      change _ + (M Y (1 / 2) : ℝ) * positionsErrorFull Y / M Y (1 / 2) = _
      rw [mul_div_cancel_left₀ _ hM]

#print axioms sources_start_mean_c_near
#print axioms dilation_error_le_sources_start_error

end LambertDigits.Additive.Model.TameModel
