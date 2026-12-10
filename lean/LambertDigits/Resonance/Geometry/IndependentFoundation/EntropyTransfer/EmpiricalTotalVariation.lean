import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CeilingDyadicCount
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EntropyCoupling
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ModelTransfer

/-!
# Total variation bounds for the literal empirical laws

The bounded-test estimates are upgraded to total variation by choosing the
actual positive-discrepancy event. Thus the bounds are dimension-free, not
merely a coordinatewise estimate multiplied by the alphabet size.
-/

open Finset Real
open scoped Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

theorem finiteTV_le_of_bounded_tests {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) {δ : ℝ}
    (h : ∀ F : α → ℝ, (∀ a, 0 ≤ F a) → (∀ a, F a ≤ 1) →
      |(∑ a, p a*F a) - ∑ a, q a*F a| ≤ δ) : finiteTV p q ≤ δ := by
  let F : α → ℝ := fun a => if q a < p a then 1 else 0
  have hF0 : ∀ a, 0 ≤ F a := by intro a; dsimp [F]; split <;> norm_num
  have hF1 : ∀ a, F a ≤ 1 := by intro a; dsimp [F]; split <;> norm_num
  have heq : finiteTV p q = (∑ a, p a*F a) - ∑ a, q a*F a := by
    rw [← couplingResidualMass_eq_finiteTV p q hp hq]
    unfold couplingResidualMass couplingResidual
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro a ha
    by_cases hh : q a < p a
    · simp only [F, if_pos hh, mul_one, min_eq_right hh.le]
    · have hle : p a ≤ q a := le_of_not_gt hh
      simp only [F, if_neg hh, mul_zero, min_eq_left hle, sub_self]
  calc finiteTV p q = (∑ a, p a*F a) - ∑ a, q a*F a := heq
    _ ≤ |(∑ a, p a*F a) - ∑ a, q a*F a| := le_abs_self _
    _ ≤ δ := h F hF0 hF1

theorem sum_dyadicLaw_mul {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N : ℕ} (hN : 0 < N) (F : α → ℝ) :
    (∑ a, dyadicLaw X N a * F a) = dyadicMean N (fun n => F (X n)) := by
  simp_rw [← dyadicSample_law X hN]
  rw [← Sample.expectation_eq_sum_law_all]
  simp only [Sample.expectation, dyadicSample, dyadicMean, Resonant.dyadicMean,
    mul_comm (1/(N : ℝ)), mul_one_div, sum_div]

theorem sum_prefixLaw_mul {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N : ℕ} (hN : 0 < N) (F : α → ℝ) :
    (∑ a, prefixLaw X N a * F a) = (∑ n ∈ range N, F (X n))/(N : ℝ) := by
  simp_rw [← prefixSample_law X hN]
  rw [← Sample.expectation_eq_sum_law_all]
  simp only [Sample.expectation, prefixSample, mul_comm (1/(N : ℝ)), mul_one_div, sum_div]

/-- The sharp prefix estimate also holds on the `range N` convention. -/
theorem abs_rangeMean_sub_le (f : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1)
    {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    |(∑ n ∈ range M, f n)/(M : ℝ) - (∑ n ∈ range N, f n)/(N : ℝ)| ≤
      ((M : ℝ)-N)/M := by
  have hsum0 : 0 ≤ ∑ n ∈ range N, f n := sum_nonneg fun n _ => hf0 n
  have hsum1 : (∑ n ∈ range N, f n) ≤ (N : ℝ) := by
    calc _ ≤ ∑ _n ∈ range N, (1 : ℝ) := sum_le_sum fun n _ => hf1 n
      _ = _ := by simp
  have hmono : (∑ n ∈ range N, f n) ≤ ∑ n ∈ range M, f n :=
    sum_le_sum_of_subset_of_nonneg (range_mono hNM) (fun n _ _ => hf0 n)
  have hsplit := sum_range_add_sum_Ico f hNM
  have htail : (∑ n ∈ Ico N M, f n) ≤ (M : ℝ)-N := by
    calc _ ≤ ∑ _n ∈ Ico N M, (1 : ℝ) := sum_le_sum fun n _ => hf1 n
      _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico, Nat.cast_sub hNM]
  apply abs_nested_means_le (by exact_mod_cast hN) (by exact_mod_cast hNM)
    hsum0 hsum1 hmono
  linarith

theorem finiteTV_prefixLaw_le {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    finiteTV (prefixLaw X M) (prefixLaw X N) ≤ ((M : ℝ)-N)/M := by
  apply finiteTV_le_of_bounded_tests _ _ (sum_prefixLaw X (hN.trans_le hNM)) (sum_prefixLaw X hN)
  intro F hF0 hF1
  rw [sum_prefixLaw_mul X (hN.trans_le hNM), sum_prefixLaw_mul X hN]
  exact abs_rangeMean_sub_le _ (fun n => hF0 (X n)) (fun n => hF1 (X n)) hN hNM

theorem finiteTV_dyadicLaw_le {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    finiteTV (dyadicLaw X M) (dyadicLaw X N) ≤ 3*((M : ℝ)-N)/M := by
  apply finiteTV_le_of_bounded_tests _ _ (sum_dyadicLaw X (hN.trans_le hNM)) (sum_dyadicLaw X hN)
  intro F hF0 hF1
  rw [sum_dyadicLaw_mul X (hN.trans_le hNM), sum_dyadicLaw_mul X hN]
  exact abs_dyadicMean_sub_le _ (fun n => hF0 (X n)) (fun n => hF1 (X n)) hN hNM

theorem finiteTV_ceilingDyadicLaw_le {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    finiteTV (ceilingDyadicLaw X d N) (dyadicLaw X (N/d)) ≤ 3*d/(N : ℝ) := by
  have hN : 0 < N := hd.trans_le hdN
  have hq : 0 < N/d := Nat.div_pos hdN hd
  unfold ceilingDyadicLaw
  apply finiteTV_le_of_bounded_tests _ _ (sum_dyadicLaw _ hN) (sum_dyadicLaw X hq)
  intro F hF0 hF1
  rw [sum_dyadicLaw_mul _ hN, sum_dyadicLaw_mul X hq]
  exact abs_ceil_dyadicMean_sub_le hd hdN (fun n => F (X n))
    (fun n => hF0 (X n)) (fun n => hF1 (X n))

end
end LambertDigits.Digits.Foundation.EntropyTransfer
