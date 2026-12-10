import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.Variance
import Mathlib.Algebra.Ring.GeomSum

/-! # Finite geometric-tail moments

Proposition needs only finite sums of divisibility indicators. A common
cutoff for the valuation is sufficient: the unrestricted CRT counting error is
summed over at most the square of that cutoff. No truncation at a modulus
depending on the sample size is required.
-/

open Finset Real

namespace LambertDigits.Averages

/-- The strict tail indicator of a natural-valued observable.
-/
noncomputable def tailIndicator (a n : ℕ) : ℝ := if a < n then 1 else 0

/-- A bounded natural number is the sum of its finite tail indicators
(Proposition, Parts 2 and 3).
-/
theorem natCast_eq_sum_tailIndicators (n A : ℕ) (hn : n ≤ A) :
    (n : ℝ) = ∑ a ∈ range A, tailIndicator a n := by
  have hfilter : (range A).filter (fun a => a < n) = range n := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  unfold tailIndicator
  rw [← sum_filter, hfilter]
  simp

/-- Two tail events for one observable intersect at the larger threshold
(Proposition, Parts 2 and 3).
-/
theorem tailIndicator_mul (a b n : ℕ) :
    tailIndicator a n * tailIndicator b n = tailIndicator (max a b) n := by
  by_cases ha : a < n <;> by_cases hb : b < n <;>
    simp [tailIndicator, ha, hb]

/-- A finite geometric sum with ratio at most `7/8` is at most eight.
This deliberately coarse absolute bound is used in Proposition.
-/
theorem sum_geometric_le_eight {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 7 / 8) (A : ℕ) :
    ∑ a ∈ range A, r ^ a ≤ 8 := by
  have hsum : 0 ≤ ∑ a ∈ range A, r ^ a := sum_nonneg fun a _ => pow_nonneg hr0 a
  have hgeom := geom_sum_mul_neg r A
  nlinarith [pow_nonneg hr0 A]

/-- The independent geometric model has an absolute finite second-moment bound.
The factor `64` is uniform in the tail cutoff and the shift `k`
(Proposition, Parts 2 and 3).
-/
theorem sum_geometric_max_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 3 / 4) (A k : ℕ) :
    ∑ a ∈ range A, ∑ b ∈ range A, q ^ (max a b + k) ≤ 64 * q ^ k := by
  have hroot0 : 0 ≤ sqrt q := sqrt_nonneg q
  have hroot : sqrt q ≤ 7 / 8 := by nlinarith [sq_sqrt hq0]
  have hroot1 : sqrt q ≤ 1 := by linarith
  have hpoint (a b : ℕ) : q ^ (max a b + k) ≤ q ^ k * (sqrt q ^ a * sqrt q ^ b) := by
    have hpow : q ^ (max a b) = sqrt q ^ (2 * max a b) := by
      rw [pow_mul, sq_sqrt hq0]
    rw [pow_add, mul_comm, hpow, ← pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hroot0 hroot1 (by omega : a + b ≤ 2 * max a b))
      (pow_nonneg hq0 k)
  calc (∑ a ∈ range A, ∑ b ∈ range A, q ^ (max a b + k))
      ≤ ∑ a ∈ range A, ∑ b ∈ range A, q ^ k * (sqrt q ^ a * sqrt q ^ b) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => hpoint a b
    _ = q ^ k * (∑ a ∈ range A, sqrt q ^ a) ^ 2 := by
        rw [pow_two, sum_mul_sum, mul_sum]
        simp only [mul_sum]
    _ ≤ q ^ k * 64 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq0 k)
        have hsum0 : 0 ≤ ∑ a ∈ range A, sqrt q ^ a :=
          sum_nonneg fun a _ => pow_nonneg hroot0 a
        have hsum := sum_geometric_le_eight hroot0 hroot A
        nlinarith
    _ = 64 * q ^ k := by ring

/-- A geometric tail with success parameter at most `1/2` has truncated mean
at most one (Proposition, Part 3).
-/
theorem sum_geometric_succ_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (A : ℕ) :
    |∑ a ∈ range A, q ^ (a + 1)| ≤ 1 := by
  have hsum0 : 0 ≤ ∑ a ∈ range A, q ^ (a + 1) :=
    sum_nonneg fun a _ => pow_nonneg hq0 _
  rw [abs_of_nonneg hsum0]
  calc (∑ a ∈ range A, q ^ (a + 1)) ≤ q * ∑ a ∈ range A, (1 / 2 : ℝ) ^ a := by
        rw [mul_sum]
        apply sum_le_sum
        intro a _
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq a) hq0
    _ ≤ q * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le A) hq0
    _ ≤ 1 := by linarith

namespace Sample

variable {ι : Type*} (S : LambertDigits.Averages.Sample ι)

/-- Squared natural observables can be expanded into finitely many joint tail
probabilities.
-/
theorem mean_sq_natCast_eq_sum_tailMeans (Z : ι → ℕ) (A : ℕ)
    (hZ : ∀ i ∈ S.s, Z i ≤ A) :
    S.mean (fun i => (Z i : ℝ) ^ 2) =
      ∑ a ∈ range A, ∑ b ∈ range A,
        S.mean (fun i => tailIndicator (max a b) (Z i)) := by
  calc S.mean (fun i => (Z i : ℝ) ^ 2)
      = S.mean (fun i => (∑ a ∈ range A, tailIndicator a (Z i)) *
          (∑ b ∈ range A, tailIndicator b (Z i))) := by
        apply S.mean_congr
        intro i hi
        rw [← natCast_eq_sum_tailIndicators (Z i) A (hZ i hi), pow_two]
    _ = ∑ a ∈ range A, ∑ b ∈ range A,
        S.mean (fun i => tailIndicator (max a b) (Z i)) := by
        simp_rw [sum_mul_sum, S.mean_sum, tailIndicator_mul]

/-- A geometric approximation to each tail probability bounds the second moment
with an explicit `A² η` counting error (Proposition, Part 3).
-/
theorem mean_sq_natCast_le_of_tail_errors (Z : ι → ℕ) (A k : ℕ)
    (hZ : ∀ i ∈ S.s, Z i ≤ A) {q η : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 3 / 4)
    (htail : ∀ a ∈ range A,
      |S.mean (fun i => tailIndicator a (Z i)) - q ^ (a + k)| ≤ η) :
    S.mean (fun i => (Z i : ℝ) ^ 2) ≤ 64 * q ^ k + (A : ℝ) ^ 2 * η := by
  rw [S.mean_sq_natCast_eq_sum_tailMeans Z A hZ]
  calc (∑ a ∈ range A, ∑ b ∈ range A,
        S.mean (fun i => tailIndicator (max a b) (Z i)))
      ≤ ∑ a ∈ range A, ∑ b ∈ range A, (q ^ (max a b + k) + η) := by
        apply sum_le_sum
        intro a ha
        apply sum_le_sum
        intro b hb
        have hab : max a b ∈ range A := mem_range.mpr <| max_lt (mem_range.mp ha)
          (mem_range.mp hb)
        have h := (abs_le.mp (htail (max a b) hab)).2
        linarith
    _ = (∑ a ∈ range A, ∑ b ∈ range A, q ^ (max a b + k)) + (A : ℝ) ^ 2 * η := by
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ 64 * q ^ k + (A : ℝ) ^ 2 * η := add_le_add (sum_geometric_max_le hq0 hq A k) le_rfl

/-- Geometric single-tail laws and approximate independence between distinct
observables imply a uniform variance bound. This is the finite probabilistic
core of Proposition, Part 3; `A` may grow logarithmically with the sample size.
-/
theorem variance_weighted_nat_sum_le_of_tail_errors {κ : Type*} (P : Finset κ)
    (c : κ → ℝ) (Z : κ → ι → ℕ) (q : κ → ℝ) (A : ℕ) {M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hc : ∀ p ∈ P, |c p| ≤ M)
    (hZ : ∀ p ∈ P, ∀ i ∈ S.s, Z p i ≤ A)
    (hq0 : ∀ p ∈ P, 0 ≤ q p) (hq : ∀ p ∈ P, q p ≤ 1 / 2)
    (htail : ∀ p ∈ P, ∀ a ∈ range A,
      |S.mean (fun i => tailIndicator a (Z p i)) - q p ^ (a + 1)| ≤ η)
    (hpair : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ∀ a ∈ range A, ∀ b ∈ range A,
      |S.mean (fun i => tailIndicator a (Z p i) * tailIndicator b (Z p' i)) -
        q p ^ (a + 1) * q p' ^ (b + 1)| ≤ η) :
    S.variance (fun i => ∑ p ∈ P, c p * (Z p i : ℝ)) ≤
      M ^ 2 * (64 * (∑ p ∈ P, q p) +
        ((P.card : ℝ) + 4 * (P.card : ℝ) ^ 2) * (A : ℝ) ^ 2 * η) := by
  have hrepr : ∀ p ∈ P, ∀ i ∈ S.s,
      (Z p i : ℝ) = ∑ a ∈ range A, tailIndicator a (Z p i) :=
    fun p hp i hi => natCast_eq_sum_tailIndicators (Z p i) A (hZ p hp i hi)
  have hv : ∀ p ∈ P,
      S.variance (fun i => (Z p i : ℝ)) ≤ 64 * q p + (A : ℝ) ^ 2 * η := by
    intro p hp
    have h := S.mean_sq_natCast_le_of_tail_errors (Z p) A 1 (hZ p hp)
      (hq0 p hp) (by linarith [hq p hp]) (htail p hp)
    exact (S.variance_le_mean_sq _).trans (by simpa only [pow_one] using h)
  have hcov : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
      |S.covariance (fun i => (Z p i : ℝ)) (fun i => (Z p' i : ℝ))| ≤
        4 * (A : ℝ) ^ 2 * η := by
    intro p hp p' hp' hne
    rw [S.covariance_congr (hrepr p hp) (hrepr p' hp')]
    simpa only [card_range] using S.abs_covariance_sums_le (range A)
      (fun a i => tailIndicator a (Z p i)) (fun b i => tailIndicator b (Z p' i))
      (fun a => q p ^ (a + 1)) (fun b => q p' ^ (b + 1)) hη hη1
      (sum_geometric_succ_le_one (hq0 p hp) (hq p hp) A)
      (sum_geometric_succ_le_one (hq0 p' hp') (hq p' hp') A)
      (htail p hp) (htail p' hp') (hpair p hp p' hp' hne)
  refine (S.variance_weighted_sum_le P c (fun p i => (Z p i : ℝ))
    (fun p => 64 * q p + (A : ℝ) ^ 2 * η) hM (by positivity) hc hv hcov).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul]
  ring

end Sample

end LambertDigits.Averages
