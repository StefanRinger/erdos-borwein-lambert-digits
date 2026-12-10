import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Geometric

/-! # Finite entropy control of total variation

The squared Hellinger distance is bounded by relative entropy, using only the
scalar Gibbs inequality `log x ≤ x-1`. Cauchy--Schwarz then gives the finite
Pinsker bound `‖p-q‖₁² ≤ 4 KL(p,q)`. The constant is deliberately not claimed
optimal; this dimension-free bound gives the full cylinder convergence required
in Theorem without any measure-theoretic compactness argument.
-/

open Finset Real

namespace LambertDigits.Averages

/-- Relative entropy of two finite probability vectors in nats.
The estimates below explicitly require positive comparison weights.
-/
noncomputable def finiteKL {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * log (p a / q a)

/-- The `L¹` distance of two finite vectors.
-/
noncomputable def finiteL1 {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, |p a - q a|

/-- The total variation distance of finite probability vectors.
-/
noncomputable def finiteTV {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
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

end LambertDigits.Averages
