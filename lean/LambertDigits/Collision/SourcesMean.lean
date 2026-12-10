import LambertDigits.Collision.TwoShiftConnection
import LambertDigits.Collision.LowFrequencyDefinition

/-!
# Finite source averages and the cost of the global exception

All normalizations use the actual real u. A comparison on the good set
costs twice the uniform test norm on the common exception.
The exceptional proportion is not conditioned.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def sourcesMean (u : ℝ) (F : ℕ → ℂ) : ℂ :=
  (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, F n) / (u : ℂ)

theorem sources_mean_sub (u : ℝ) (F G : ℕ → ℂ) :
    sourcesMean u F - sourcesMean u G = sourcesMean u (fun n => F n - G n) := by
  simp only [sourcesMean, Finset.sum_sub_distrib, sub_div]

theorem sources_mean_of_real_re (u : ℝ) (G : ℕ → ℝ) :
    (sourcesMean u (fun n => Complex.ofReal (G n))).re =
      (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, G n) / u := by
  have he : sourcesMean u (fun n => Complex.ofReal (G n)) =
      Complex.ofReal ((∑ n ∈ LambertDigits.Arithmetic.Model.sample u, G n) / u) := by
    unfold sourcesMean
    push_cast
    rfl
  rw [he, Complex.ofReal_re]

theorem sources_mean_norm_le {u : ℝ} (hu : 0 < u) (F : ℕ → ℂ) :
    ‖sourcesMean u F‖ ≤ (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, ‖F n‖) / u := by
  unfold sourcesMean
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) hu.le

theorem sources_mean_difference_norm_le {u : ℝ} (hu : 0 < u) (F G : ℕ → ℂ) :
    ‖sourcesMean u F - sourcesMean u G‖ ≤
      (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, ‖F n - G n‖) / u := by
  rw [sources_mean_sub]
  exact sources_mean_norm_le hu _

theorem global_bad_indicator_sum (X u : ℝ) :
    (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, if globalGood X u n then (0 : ℝ) else 1) =
      ((globalBad X u (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) := by
  rw [globalBad, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hg : globalGood X u n <;> simp only [hg, not_true_eq_false, not_false_eq_true,
    if_true, if_false]

/-- A comparison on the actual global good set, without changing the source
distribution and with an explicit exceptional loss. -/
theorem sources_mean_bad_comparison {X u M : ℝ} (hu : 0 < u)
    (F G : ℕ → ℂ) (B : ℕ → ℝ)
    (hF : ∀ n, ‖F n‖ ≤ M) (hG : ∀ n, ‖G n‖ ≤ M)
    (hB : ∀ n, 0 ≤ B n)
    (hgood : ∀ n ∈ LambertDigits.Arithmetic.Model.sample u, globalGood X u n → ‖F n - G n‖ ≤ B n) :
    ‖sourcesMean u F - sourcesMean u G‖ ≤
      (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, B n) / u + 2 * M * globalException X u := by
  calc
    _ ≤ (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, ‖F n - G n‖) / u :=
      sources_mean_difference_norm_le hu F G
    _ ≤ (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
        (B n + 2 * M * (if globalGood X u n then (0 : ℝ) else 1))) / u := by
      apply div_le_div_of_nonneg_right _ hu.le
      apply Finset.sum_le_sum
      intro n hn
      by_cases hg : globalGood X u n
      · simpa only [if_pos hg, mul_zero, add_zero] using hgood n hn hg
      · rw [if_neg hg, mul_one]
        have hh := (norm_sub_le (F n) (G n)).trans (add_le_add (hF n) (hG n))
        linarith [hB n]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, global_bad_indicator_sum]
      change ((∑ n ∈ LambertDigits.Arithmetic.Model.sample u, B n) +
        2 * M * ((globalBad X u (LambertDigits.Arithmetic.Model.sample u)).card : ℝ)) / u =
          (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, B n) / u +
            2 * M * (((globalBad X u (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) / u)
      ring

def meanDefect (X u : ℝ) (n b : ℕ) : ℝ :=
  (meanCount X u (n + b) : ℝ) - (meanCount X u n : ℝ) - (b : ℝ)

theorem mean_difference_mean_eq_sources_mean (X u : ℝ) (b : ℕ) (F : ℝ → ℂ) :
    meanDifferenceMean X u b (fun j => F ((j : ℝ) - b)) =
      sourcesMean u (fun n => F (meanDefect X u n b)) := by
  unfold meanDifferenceMean sourcesMean meanDefect
  simp only [Int.cast_sub, Int.cast_natCast]

theorem omega_defect_cast (n b : ℕ) :
    (omegaDefect n b : ℝ) =
      (LambertDigits.Arithmetic.Model.omega (n + b) : ℝ) - (LambertDigits.Arithmetic.Model.omega n : ℝ) - (b : ℝ) := by
  simp only [omegaDefect, Int.cast_sub, Int.cast_natCast]

theorem omega_defect_on_global_good {X u : ℝ} {n b : ℕ}
    (hn : globalGood X u n) (hb : b ≤ H X) :
    (omegaDefect n b : ℝ) = meanDefect X u n b + restDelta X u n b := by
  rw [omega_defect_cast]
  exact omega_difference_on_global_good hn hb

theorem deep_omega_contribution_eq_sum_sources_mean (X u : ℝ) :
    deepOmegaContribution X u = ∑ b ∈ Icc 1 (H X),
      sourcesMean u (fun n => kernel (L₀ X) (omegaDefect n b : ℝ)) := by
  unfold deepOmegaContribution sourcesMean LambertDigits.Arithmetic.Model.sample
  rw [← Finset.sum_div]
  ring

#print axioms sources_mean_bad_comparison
#print axioms omega_defect_on_global_good

end LambertDigits.Collision
