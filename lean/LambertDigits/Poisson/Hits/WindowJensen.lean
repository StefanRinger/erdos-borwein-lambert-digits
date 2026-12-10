import LambertDigits.Probability.EndpointConditional
import Mathlib.Algebra.BigOperators.Field

/-!
# Jensen before the dilation average

The initial class and window position are averaged here, while the
absolute value remains separate for each dilation. Only afterwards
is averaging over d performed. A small absolute value of the global
signed average is never used as a substitute.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Poisson.Hits

theorem norm_weighted_mean_sub_le_of_expectation {S : Type*} [Fintype S]
    (p : S → ℝ) (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (z : S → ℂ) (b : ℂ) :
    ‖(∑ s, (p s : ℂ) * z s) - b‖ ≤ ∑ s, p s * ‖z s - b‖ := by
  have he : (∑ s, (p s : ℂ) * z s) - b =
      LambertDigits.Probability.expectationC p (fun s => z s - b) := by
    rw [LambertDigits.Probability.expectation_c_sub, LambertDigits.Probability.expectation_c_constant p hp1]
    rfl
  rw [he]
  exact LambertDigits.Probability.norm_expectation_c_le hp0 _

theorem norm_finite_mean_sub_le {X : Type*} [Fintype X]
    (hX : 0 < Fintype.card X) (z : X → ℂ) (b : ℂ) :
    ‖(∑ x, z x) / (Fintype.card X : ℂ) - b‖ ≤
      (∑ x, ‖z x - b‖) / (Fintype.card X : ℝ) := by
  have hc : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have he : (∑ x, z x) / (Fintype.card X : ℂ) - b =
      (∑ x, (z x - b)) / (Fintype.card X : ℂ) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [he, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

/-- Separate absolute error for every d; only s and x are averaged inside. -/
theorem norm_classes_start_mean_sub_le
    {S X : Type*} [Fintype S] [Fintype X]
    (hX : 0 < Fintype.card X)
    (p : S → ℝ) (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (z : S → X → ℂ) (b : ℂ) :
    ‖(∑ s, (p s : ℂ) * ((∑ x, z s x) / (Fintype.card X : ℂ))) - b‖ ≤
      ∑ s, p s * ((∑ x, ‖z s x - b‖) / (Fintype.card X : ℝ)) := by
  apply (norm_weighted_mean_sub_le_of_expectation p hp0 hp1 _ b).trans
  apply sum_le_sum
  intro s _
  exact mul_le_mul_of_nonneg_left (norm_finite_mean_sub_le hX (z s) b) (hp0 s)

/-- The full dilation average retains the per-d absolute error. -/
theorem absolute_dilation_mean_jensen
    {S D X : Type*} [Fintype S] [Fintype D] [Fintype X]
    (hX : 0 < Fintype.card X)
    (p : S → ℝ) (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (z : S → D → X → ℂ) (b : D → ℂ) :
    (∑ d, ‖(∑ s, (p s : ℂ) *
        ((∑ x, z s d x) / (Fintype.card X : ℂ))) - b d‖) /
        (Fintype.card D : ℝ) ≤
      (∑ d, ∑ s, p s * ((∑ x, ‖z s d x - b d‖) / (Fintype.card X : ℝ))) /
        (Fintype.card D : ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro d _
  exact norm_classes_start_mean_sub_le hX p hp0 hp1 (fun s x => z s d x) (b d)

/-- Only finite sums are reordered; the absolute values are already inside. -/
theorem dilation_error_mean_rearrange
    {S D X : Type*} [Fintype S] [Fintype D] [Fintype X]
    (p : S → ℝ) (e : S → D → X → ℝ) :
    (∑ d, ∑ s, p s * ((∑ x, e s d x) / (Fintype.card X : ℝ))) /
        (Fintype.card D : ℝ) =
      ∑ s, p s * ((∑ d, ∑ x, e s d x) /
        ((Fintype.card D : ℝ) * Fintype.card X)) := by
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum, ← sum_div, ← mul_div_assoc, div_div,
    mul_comm (Fintype.card X : ℝ) (Fintype.card D : ℝ), mul_div_assoc]

/-- S-W's original class-weighted absolute error controls the absolute
dilation average, with no loss of the number of dilations. -/
theorem absolute_dilation_mean_le_classes_mean
    {S D X : Type*} [Fintype S] [Fintype D] [Fintype X]
    (hX : 0 < Fintype.card X)
    (p : S → ℝ) (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (z : S → D → X → ℂ) (b : D → ℂ) :
    (∑ d, ‖(∑ s, (p s : ℂ) *
        ((∑ x, z s d x) / (Fintype.card X : ℂ))) - b d‖) /
        (Fintype.card D : ℝ) ≤
      ∑ s, p s * ((∑ d, ∑ x, ‖z s d x - b d‖) /
        ((Fintype.card D : ℝ) * Fintype.card X)) :=
  (absolute_dilation_mean_jensen hX p hp0 hp1 z b).trans_eq
    (dilation_error_mean_rearrange p (fun s d x => ‖z s d x - b d‖))

#print axioms absolute_dilation_mean_jensen
#print axioms absolute_dilation_mean_le_classes_mean

end LambertDigits.Poisson.Hits
