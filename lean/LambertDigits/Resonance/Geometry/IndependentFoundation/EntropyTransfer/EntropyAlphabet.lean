import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteEntropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Finite alphabet entropy in nats

No entropy axiom is introduced. All `H` and `finiteEntropy` quantities in this module are in nats.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

namespace Sample

variable {ι α : Type*} [DecidableEq α] (S : Sample ι)

theorem support_nonempty : S.s.Nonempty := by
  rcases S.s.eq_empty_or_nonempty with h | h
  · have hs := S.sum_w
    rw [h, sum_empty] at hs
    exact absurd hs (by norm_num)
  · exact h

theorem H_le_log_card (X : ι → α) (T : Finset α)
    (hT : ∀ i ∈ S.s, X i ∈ T) : S.H X ≤ log T.card := by
  have hTne : 0 < T.card := by
    obtain ⟨i, hi⟩ := S.support_nonempty
    exact card_pos.2 ⟨X i, hT i hi⟩
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hTne
  have h := S.H_le_crossEntropy X (fun _ => 1 / (T.card : ℝ))
    (fun _ _ => by positivity) ?_ (fun _ _ _ => by positivity)
  · simpa only [expectation, ← sum_mul, S.sum_w, one_mul, one_div,
      log_inv, neg_neg] using h
  · calc ∑ a ∈ S.s.image X, 1 / (T.card : ℝ) ≤ ∑ a ∈ T, 1 / (T.card : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
            (fun _ _ _ => by positivity)
          obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
          exact hT i hi
      _ = 1 := by rw [sum_const, nsmul_eq_mul]; field_simp

theorem H_pi_le_sum {R : ℕ} (E : ι → Fin R → α) :
    S.H E ≤ ∑ j : Fin R, S.H (fun i => E i j) := by
  have h := S.H_le_crossEntropy E
    (fun e => ∏ j : Fin R, S.law (fun i => E i j) (e j))
    (fun e _ => prod_nonneg fun j _ => S.law_nonneg _ _) ?_ ?_
  · refine h.trans (le_of_eq ?_)
    simp_rw [S.H_eq_expectation]
    unfold expectation
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rcases (S.w_nonneg i hi).eq_or_lt with h0 | hw
    · rw [← h0]; simp
    · dsimp only
      rw [log_prod (fun j _ => (hw.trans_le (S.w_le_law (fun i' => E i' j) hi)).ne'),
        ← sum_neg_distrib, mul_sum]
  · calc ∑ e ∈ S.s.image E, ∏ j : Fin R, S.law (fun i => E i j) (e j)
        ≤ ∑ e ∈ Fintype.piFinset (fun j : Fin R => S.s.image fun i => E i j),
            ∏ j : Fin R, S.law (fun i => E i j) (e j) := by
          refine sum_le_sum_of_subset_of_nonneg ?_
            (fun e _ _ => prod_nonneg fun j _ => S.law_nonneg _ _)
          intro e he
          obtain ⟨i, hi, rfl⟩ := mem_image.1 he
          exact Fintype.mem_piFinset.2 fun j => mem_image_of_mem (fun i => E i j) hi
      _ = ∏ j : Fin R, ∑ a ∈ S.s.image (fun i => E i j), S.law (fun i => E i j) a :=
          (prod_univ_sum _ _).symm
      _ = 1 := by simp only [S.sum_law, prod_const_one]
  · intro i hi hw
    exact prod_pos fun j _ => hw.trans_le (S.w_le_law (fun i' => E i' j) hi)

theorem H_le_sum_of_determined {β : Type*} [DecidableEq β] {R : ℕ}
    (X : ι → β) (E : ι → Fin R → α)
    (h : ∀ i ∈ S.s, ∀ j ∈ S.s, E j = E i → X j = X i) :
    S.H X ≤ ∑ k : Fin R, S.H (fun i => E i k) :=
  (S.H_le_of_determined X E h).trans (S.H_pi_le_sum E)

theorem H_eq_sum_of_mapsTo (X : ι → α) (T : Finset α)
    (hT : ∀ i ∈ S.s, X i ∈ T) :
    S.H X = ∑ a ∈ T, negMulLog (S.law X a) := by
  unfold H
  have hn (t : ℝ) : t * -log t = negMulLog t := by unfold negMulLog; ring
  simp_rw [hn]
  refine sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    exact hT i hi
  · have hzero : S.law X a = 0 := by
      unfold law
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨his, hX⟩ := mem_filter.1 hi
      exact absurd (mem_image.2 ⟨i, his, hX⟩) ha
    rw [hzero, negMulLog_zero]

theorem sum_law_univ [Fintype α] (X : ι → α) : ∑ a, S.law X a = 1 := by
  unfold law
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) S.w, S.sum_w]

end Sample

/-- Shannon entropy of a finite real probability vector, in nats. -/
def finiteEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, negMulLog (p a)

def finiteKL {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * log (p a / q a)

def finiteL1 {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, |p a - q a|

def finiteTV {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  finiteL1 p q / 2

/-- The scalar Hellinger contribution is bounded by the scalar relative-entropy
contribution, directly from the logarithmic Gibbs inequality.
-/
theorem sqrt_sub_sq_le_relativeEntropyTerm {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (sqrt p - sqrt q) ^ 2 ≤ p * log (p / q) - p + q := by
  rcases hp.eq_or_lt with hp0 | hp0
  · rw [← hp0, sqrt_zero, zero_sub, neg_sq, sq_sqrt hq.le]
    simp only [zero_mul, sub_zero, zero_add, le_refl]
  · have hsp := sqrt_pos.mpr hp0
    have hsq := sqrt_pos.mpr hq
    have hlog := log_le_sub_one_of_pos (div_pos hsq hsp)
    rw [log_div hsq.ne' hsp.ne', log_sqrt hq.le, log_sqrt hp] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * p)
    have hr : 2 * p * (sqrt q / sqrt p - 1) = 2 * sqrt p * sqrt q - 2 * p := by
      calc 2 * p * (sqrt q / sqrt p - 1)
          = 2 * (sqrt p) ^ 2 * (sqrt q / sqrt p - 1) := by rw [sq_sqrt hp]
        _ = 2 * sqrt p * sqrt q - 2 * p := by
          field_simp
          nlinarith [sq_sqrt hp]
    rw [hr] at hm
    rw [log_div hp0.ne' hq.ne']
    nlinarith [sq_sqrt hp, sq_sqrt hq.le]

/-- Squared Hellinger distance is at most finite relative entropy.
-/
theorem sum_sqrt_sub_sq_le_finiteKL {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 < q a)
    (hpsum : ∑ a, p a = 1) (hqsum : ∑ a, q a = 1) :
    ∑ a, (sqrt (p a) - sqrt (q a)) ^ 2 ≤ finiteKL p q := by
  calc ∑ a, (sqrt (p a) - sqrt (q a)) ^ 2
      ≤ ∑ a, (p a * log (p a / q a) - p a + q a) :=
        sum_le_sum fun a _ => sqrt_sub_sq_le_relativeEntropyTerm (hp a) (hq a)
    _ = finiteKL p q := by
      rw [sum_add_distrib, sum_sub_distrib, hpsum, hqsum, sub_add_cancel]
      rfl

/-- The companion Hellinger sum is at most four for probability vectors.
-/
theorem sum_sqrt_add_sq_le_four {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hpsum : ∑ a, p a = 1) (hqsum : ∑ a, q a = 1) :
    ∑ a, (sqrt (p a) + sqrt (q a)) ^ 2 ≤ 4 := by
  calc ∑ a, (sqrt (p a) + sqrt (q a)) ^ 2
      ≤ ∑ a, 2 * (p a + q a) := by
        refine sum_le_sum fun a _ => ?_
        nlinarith [sq_sqrt (hp a), sq_sqrt (hq a),
          sq_nonneg (sqrt (p a) - sqrt (q a))]
    _ = 4 := by rw [← mul_sum, sum_add_distrib, hpsum, hqsum]; norm_num

/-- **Finite Pinsker inequality with a nonoptimal absolute constant.** The bound
`‖p-q‖₁² ≤ 4 KL(p,q)` suffices for the unchanged cylinder limits in Theorem.
All arguments remain finite sums in the `Sample` framework.
-/
theorem finiteL1_sq_le_four_mul_finiteKL {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 < q a)
    (hpsum : ∑ a, p a = 1) (hqsum : ∑ a, q a = 1) :
    finiteL1 p q ^ 2 ≤ 4 * finiteKL p q := by
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset α)
    (r := fun a => |p a - q a|) (f := fun a => (sqrt (p a) - sqrt (q a)) ^ 2)
    (g := fun a => (sqrt (p a) + sqrt (q a)) ^ 2)
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (fun a _ => by
      rw [sq_abs, ← mul_pow]
      have heq : (sqrt (p a) - sqrt (q a)) * (sqrt (p a) + sqrt (q a)) = p a - q a := by
        nlinarith [sq_sqrt (hp a), sq_sqrt (hq a).le]
      rw [heq])
  have hminus := sum_sqrt_sub_sq_le_finiteKL p q hp hq hpsum hqsum
  have hplus := sum_sqrt_add_sq_le_four p q hp (fun a => (hq a).le) hpsum hqsum
  have hKL : 0 ≤ finiteKL p q := (sum_nonneg fun _ _ => sq_nonneg _).trans hminus
  exact hCS.trans ((mul_le_mul hminus hplus (sum_nonneg fun _ _ => sq_nonneg _) hKL).trans_eq
    (mul_comm _ _))

/-- The corresponding total variation bound is `TV² ≤ KL`.
-/
theorem finiteTV_sq_le_finiteKL {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 < q a)
    (hpsum : ∑ a, p a = 1) (hqsum : ∑ a, q a = 1) :
    finiteTV p q ^ 2 ≤ finiteKL p q := by
  have h := finiteL1_sq_le_four_mul_finiteKL p q hp hq hpsum hqsum
  unfold finiteTV
  nlinarith

theorem sum_uniform {α : Type*} [Fintype α] [Nonempty α] :
    (∑ _a : α, 1 / (Fintype.card α : ℝ)) = 1 := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem finiteKL_uniform_eq_entropy_gap {α : Type*} [Fintype α] [Nonempty α]
    (p : α → ℝ) (hp : ∑ a, p a = 1) :
    finiteKL p (fun _ => 1 / (Fintype.card α : ℝ)) =
      log (Fintype.card α) - finiteEntropy p := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht (a : α) : p a * log (p a / (1 / (Fintype.card α : ℝ))) =
      p a * log (Fintype.card α) - negMulLog (p a) := by
    by_cases h : p a = 0
    · simp only [h, zero_mul, negMulLog_zero, sub_zero]
    · rw [one_div, div_inv_eq_mul, log_mul h hc, negMulLog]; ring
  unfold finiteKL
  simp_rw [ht]
  rw [sum_sub_distrib, ← sum_mul, hp, one_mul]
  rfl

theorem abs_sub_le_finiteL1 {α : Type*} [Fintype α] (p q : α → ℝ) (a : α) :
    |p a - q a| ≤ finiteL1 p q :=
  single_le_sum (f := fun b => |p b - q b|) (fun _ _ => abs_nonneg _) (mem_univ a)

theorem finiteL1_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ finiteL1 p q :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem finiteL1_uniform_sq_le_entropy_gap {α : Type*} [Fintype α] [Nonempty α]
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    finiteL1 p (fun _ => 1 / (Fintype.card α : ℝ)) ^ 2 ≤
      4 * (log (Fintype.card α) - finiteEntropy p) := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h := finiteL1_sq_le_four_mul_finiteKL p
    (fun _ => 1 / (Fintype.card α : ℝ)) hp
    (fun _ => one_div_pos.mpr hc) hsum sum_uniform
  rwa [finiteKL_uniform_eq_entropy_gap _ hsum] at h

namespace Sample

theorem H_eq_finiteEntropy {ι α : Type*} [Fintype α] [DecidableEq α]
    (S : Sample ι) (X : ι → α) : S.H X = finiteEntropy (S.law X) :=
  S.H_eq_sum_of_mapsTo X univ (fun _ _ => mem_univ _)

end Sample

end
end LambertDigits.Digits.Foundation.EntropyTransfer
