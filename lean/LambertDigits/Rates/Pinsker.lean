import LambertDigits.Rates.FiniteVariation
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Uniform

/-! # Sharp finite Pinsker and the entropy deficit in bits

The factor `1/2` is the sharp natural-log Pinsker constant for the entropy frame
and word estimates. The uniform-law adapter keeps the conversion
from bits explicit.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Real LambertDigits.Probability LambertDigits.Averages

namespace LambertDigits.Rates

/-- Total variation is the signed mass on the positive-difference event. -/
theorem finiteTV_eq_positive_event {α : Type*} [Fintype α]
    (p q : α → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    finiteTV p q = (∑ a ∈ univ.filter (fun a => q a ≤ p a), p a) -
      ∑ a ∈ univ.filter (fun a => q a ≤ p a), q a := by
  let A := univ.filter (fun a => q a ≤ p a)
  have ht : ∀ a, |p a - q a| =
      2 * (if a ∈ A then p a - q a else 0) - (p a - q a) := by
    intro a
    by_cases ha : q a ≤ p a
    · simp [A, ha, abs_of_nonneg (sub_nonneg.mpr ha)]; ring
    · simp [A, ha, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ha))]
  unfold finiteTV finiteL1
  simp_rw [ht]
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hp, hq]
  simp only [sub_self, sub_zero, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [A, mem_filter, mem_univ, true_and]
  rw [← sum_filter, sum_sub_distrib]

/-- Sharp Pinsker for finite probability vectors, including zero reference
weights when absolute continuity holds. -/
theorem sharp_finite_pinsker {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hpq : absoluteContinuous p q) :
    finiteTV p q ^ 2 ≤ kl p q / 2 := by
  rw [finiteTV_eq_positive_event p q hp1 hq1]
  have h := sharp_event_sq_le_kl (⟨p, hp, hp1⟩ : Law α)
    (⟨q, hq, hq1⟩ : Law α) hpq (univ.filter (fun a => q a ≤ p a))
  dsimp at h
  linarith

/-- Sharp Pinsker against the uniform vector, with entropy measured in bits. -/
theorem sharp_uniform_pinsker {α : Type*} [Fintype α] [Nonempty α]
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    finiteTV p (fun _ => 1 / (Fintype.card α : ℝ)) ^ 2 ≤
      (log 2 / 2) * (logb 2 (Fintype.card α) - finiteEntropy p) := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h := sharp_finite_pinsker p (fun _ => 1 / (Fintype.card α : ℝ))
    hp (fun _ => (one_div_pos.mpr hc).le) hp1 sum_uniform
    (fun _ _ => (one_div_pos.mpr hc).ne')
  change _ ≤ finiteKL p (fun _ => 1 / (Fintype.card α : ℝ)) / 2 at h
  rw [finiteKL_uniform_eq_entropy_gap p hp1] at h
  nlinarith

/-- The sharp bit-entropy estimate for an actual finite sample. -/
theorem sharp_sample_uniform_pinsker {ι α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (S : Sample ι) (X : ι → α) :
    finiteTV (S.law X) (fun _ => 1 / (Fintype.card α : ℝ)) ^ 2 ≤
      (log 2 / 2) * (logb 2 (Fintype.card α) - S.H X) := by
  simpa only [S.H_eq_finiteEntropy X] using
    sharp_uniform_pinsker (S.law X) (S.law_nonneg X) (S.sum_law_univ X)

#print axioms sharp_finite_pinsker
#print axioms sharp_uniform_pinsker
#print axioms sharp_sample_uniform_pinsker

end LambertDigits.Rates
