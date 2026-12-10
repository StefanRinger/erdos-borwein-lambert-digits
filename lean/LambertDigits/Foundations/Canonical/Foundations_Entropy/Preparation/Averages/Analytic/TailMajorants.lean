import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.TailMoments

/-! # Second moments from summable tail majorants

These elementary finite estimates turn a Rankin bound for divisibility into the
uniform higher-prime-power estimate in Part 2 of Proposition. The geometric
tails start at exponent two, so their sum over primes is absolutely convergent.
-/

open Finset

namespace LambertDigits.Averages

/-- A shifted finite geometric series is bounded uniformly in its length
(Proposition, Part 2).
-/
theorem sum_geometric_shift_le_eight_mul {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 7 / 8)
    (A k : ℕ) : (∑ a ∈ range A, q ^ (a + k)) ≤ 8 * q ^ k := by
  simp_rw [pow_add]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geometric_le_eight hq0 hq A) (pow_nonneg hq0 _)

namespace Sample

variable {ι κ : Type*} (S : LambertDigits.Averages.Sample ι)

/-- Products of bounded natural observables expand into joint tail means
(Proposition, Part 2).
-/
theorem mean_natCast_mul_eq_sum_tailMeans (Z Z' : ι → ℕ) (A : ℕ)
    (hZ : ∀ i ∈ S.s, Z i ≤ A) (hZ' : ∀ i ∈ S.s, Z' i ≤ A) :
    S.mean (fun i => (Z i : ℝ) * (Z' i : ℝ)) =
      ∑ a ∈ range A, ∑ b ∈ range A,
        S.mean (fun i => tailIndicator a (Z i) * tailIndicator b (Z' i)) := by
  calc S.mean (fun i => (Z i : ℝ) * (Z' i : ℝ))
      = S.mean (fun i => (∑ a ∈ range A, tailIndicator a (Z i)) *
          (∑ b ∈ range A, tailIndicator b (Z' i))) := by
        apply S.mean_congr
        intro i hi
        rw [← natCast_eq_sum_tailIndicators (Z i) A (hZ i hi),
          ← natCast_eq_sum_tailIndicators (Z' i) A (hZ' i hi)]
    _ = _ := by simp_rw [sum_mul_sum, S.mean_sum]

/-- A geometric upper bound on every tail bounds the second moment, without a
cutoff error (Proposition, Part 2).
-/
theorem mean_sq_natCast_le_of_tail_bounds (Z : ι → ℕ) (A k : ℕ)
    (hZ : ∀ i ∈ S.s, Z i ≤ A) {C q : ℝ} (hC : 0 ≤ C)
    (hq0 : 0 ≤ q) (hq : q ≤ 3 / 4)
    (htail : ∀ a ∈ range A, S.mean (fun i => tailIndicator a (Z i)) ≤ C * q ^ (a + k)) :
    S.mean (fun i => (Z i : ℝ) ^ 2) ≤ 64 * C * q ^ k := by
  rw [S.mean_sq_natCast_eq_sum_tailMeans Z A hZ]
  calc (∑ a ∈ range A, ∑ b ∈ range A,
        S.mean (fun i => tailIndicator (max a b) (Z i)))
      ≤ ∑ a ∈ range A, ∑ b ∈ range A, C * q ^ (max a b + k) := by
        apply sum_le_sum
        intro a ha
        apply sum_le_sum
        intro b hb
        exact htail (max a b) (mem_range.mpr (max_lt (mem_range.mp ha) (mem_range.mp hb)))
    _ = C * ∑ a ∈ range A, ∑ b ∈ range A, q ^ (max a b + k) := by
        simp only [mul_sum]
    _ ≤ C * (64 * q ^ k) :=
        mul_le_mul_of_nonneg_left (sum_geometric_max_le hq0 hq A k) hC
    _ = 64 * C * q ^ k := by ring

/-- Product geometric tail bounds control the joint second moment of different
observables (Proposition, Part 2).
-/
theorem mean_natCast_mul_le_of_tail_bounds (Z Z' : ι → ℕ) (A k : ℕ)
    (hZ : ∀ i ∈ S.s, Z i ≤ A) (hZ' : ∀ i ∈ S.s, Z' i ≤ A)
    {C q q' : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq : q ≤ 7 / 8)
    (hq'0 : 0 ≤ q') (hq' : q' ≤ 7 / 8)
    (hpair : ∀ a ∈ range A, ∀ b ∈ range A,
      S.mean (fun i => tailIndicator a (Z i) * tailIndicator b (Z' i)) ≤
        C * q ^ (a + k) * q' ^ (b + k)) :
    S.mean (fun i => (Z i : ℝ) * (Z' i : ℝ)) ≤ 64 * C * q ^ k * q' ^ k := by
  rw [S.mean_natCast_mul_eq_sum_tailMeans Z Z' A hZ hZ']
  calc (∑ a ∈ range A, ∑ b ∈ range A,
        S.mean (fun i => tailIndicator a (Z i) * tailIndicator b (Z' i)))
      ≤ ∑ a ∈ range A, ∑ b ∈ range A, C * q ^ (a + k) * q' ^ (b + k) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => hpair a ha b hb
    _ = C * ((∑ a ∈ range A, q ^ (a + k)) * ∑ b ∈ range A, q' ^ (b + k)) := by
        rw [sum_mul_sum]
        simp only [mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ ≤ C * ((8 * q ^ k) * (8 * q' ^ k)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact mul_le_mul (sum_geometric_shift_le_eight_mul hq0 hq A k)
          (sum_geometric_shift_le_eight_mul hq'0 hq' A k)
          (sum_nonneg fun b _ => pow_nonneg hq'0 _) (by positivity)
    _ = 64 * C * q ^ k * q' ^ k := by ring

/-- Diagonal and off-diagonal moment bounds give a summable global second
moment (Proposition, Part 2).
-/
theorem mean_sq_sum_natCast_le_of_moment_bounds (P : Finset κ) (Z : κ → ι → ℕ)
    (q : κ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ p ∈ P, S.mean (fun i => (Z p i : ℝ) ^ 2) ≤ C * q p ^ 2)
    (hpair : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
      S.mean (fun i => (Z p i : ℝ) * (Z p' i : ℝ)) ≤ C * q p ^ 2 * q p' ^ 2) :
    S.mean (fun i => (∑ p ∈ P, (Z p i : ℝ)) ^ 2) ≤
      C * ((∑ p ∈ P, q p ^ 2) + (∑ p ∈ P, q p ^ 2) ^ 2) := by
  classical
  have hexp : S.mean (fun i => (∑ p ∈ P, (Z p i : ℝ)) ^ 2) =
      ∑ p ∈ P, ∑ p' ∈ P, S.mean (fun i => (Z p i : ℝ) * (Z p' i : ℝ)) := by
    simp_rw [pow_two, sum_mul_sum, S.mean_sum]
  rw [hexp]
  calc (∑ p ∈ P, ∑ p' ∈ P, S.mean (fun i => (Z p i : ℝ) * (Z p' i : ℝ)))
      ≤ ∑ p ∈ P, ∑ p' ∈ P,
          ((if p' = p then C * q p ^ 2 else 0) + C * q p ^ 2 * q p' ^ 2) := by
        apply sum_le_sum
        intro p hp
        apply sum_le_sum
        intro p' hp'
        by_cases heq : p' = p
        · subst p'
          simp only [← pow_two]
          exact (hdiag p hp).trans (le_add_of_nonneg_right (by positivity))
        · simp only [if_neg heq, zero_add]
          exact hpair p hp p' hp' (Ne.symm heq)
    _ = C * ((∑ p ∈ P, q p ^ 2) + (∑ p ∈ P, q p ^ 2) ^ 2) := by
        simp only [sum_add_distrib]
        have hdiag' : (∑ p ∈ P, ∑ p' ∈ P, if p' = p then C * q p ^ 2 else 0) =
            C * ∑ p ∈ P, q p ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun p hp => by simp only [sum_ite_eq', if_pos hp]
        rw [hdiag']
        simp only [← mul_sum, ← sum_mul]
        ring

/-- Weighted natural observables are controlled by their unweighted second
moment whenever all coefficient magnitudes are at most `M`.
-/
theorem variance_weighted_nat_sum_le_mean_sq (P : Finset κ) (c : κ → ℝ)
    (Z : κ → ι → ℕ) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ p ∈ P, |c p| ≤ M) :
    S.variance (fun i => ∑ p ∈ P, c p * (Z p i : ℝ)) ≤
      M ^ 2 * S.mean (fun i => (∑ p ∈ P, (Z p i : ℝ)) ^ 2) := by
  refine (S.variance_le_mean_sq _).trans ?_
  rw [← S.mean_const_mul]
  apply S.mean_mono
  intro i _
  have habs : |∑ p ∈ P, c p * (Z p i : ℝ)| ≤ M * ∑ p ∈ P, (Z p i : ℝ) := by
    calc |∑ p ∈ P, c p * (Z p i : ℝ)| ≤ ∑ p ∈ P, |c p * (Z p i : ℝ)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P, M * (Z p i : ℝ) := by
          apply sum_le_sum
          intro p hp
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (Z p i : ℝ) from Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hc p hp) (Nat.cast_nonneg _)
      _ = M * ∑ p ∈ P, (Z p i : ℝ) := (mul_sum P _ _).symm
  have h := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr habs
  simpa only [sq_abs, mul_pow] using h

end Sample

end LambertDigits.Averages
