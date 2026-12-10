import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.Proposition31
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Codes

/-! # Near-field entropy and centered remainder costs

The integer remainder vector in Proposition uses exactly the real remainder
of Proposition after casting. Coordinatewise variance bounds imply the
near-field entropy estimate, and Cauchy--Schwarz controls centered remainder
means in the far-field reconstruction.
-/

open Finset Real

namespace LambertDigits.Averages

/-- The integer form of the exact arithmetic remainder in Proposition,
used as the near-field observable in Proposition.
-/
noncomputable def integerRemainder (f : ℕ → ℤ) (L : ℕ) (y : ℝ) (n : ℤ) : ℤ :=
  f n.natAbs - ∑ p ∈ (⌊y⌋₊).primesLE.filter (fun p => ¬ p ∣ L),
    if (p : ℤ) ∣ n then f p else 0

/-- The integer and real remainders agree exactly.
-/
theorem integerRemainder_cast (f : ℕ → ℤ) (L : ℕ) (y : ℝ) (n : ℤ) :
    (integerRemainder f L y n : ℝ) = arithmeticRemainder f L y n := by
  simp only [integerRemainder, arithmeticRemainder, primeDivisorSum, Int.cast_sub,
    Int.cast_sum, Int.cast_ite, Int.cast_zero, mul_ite, mul_one, mul_zero]

/-- The near-field vector stores the consecutive positive shifts `1,…,M`
from Proposition.
-/
noncomputable def nearRemainder (f : ℕ → ℤ) (L : ℕ) (y : ℝ) (M : ℕ)
    (n : ℤ) : Fin M → ℤ := fun j => integerRemainder f L y (n + (j.val + 1 : ℕ))

namespace Sample

variable {ι : Type*} (S : Sample ι)

/-- Centered mean absolute deviation is bounded by the square root of variance
(Proposition, far-field estimate).
-/
theorem mean_abs_centered_le_sqrt_variance (X : ι → ℝ) :
    S.mean (fun i => |X i - S.mean X|) ≤ sqrt (S.variance X) :=
  S.mean_abs_le_sqrt_mean_sq (fun i => X i - S.mean X)

/-- The absolute value of a finite mean is at most the mean absolute value
(Proposition, far-field estimate).
-/
theorem abs_mean_le_mean_abs (X : ι → ℝ) : |S.mean X| ≤ S.mean (fun i => |X i|) := by
  calc |S.mean X| ≤ ∑ i ∈ S.s, |S.w i * X i| := abs_sum_le_sum_abs _ _
    _ = S.mean (fun i => |X i|) := by
      apply sum_congr rfl
      intro i hi
      rw [abs_mul, abs_of_nonneg (S.w_nonneg i hi)]

/-- Centering costs at most a factor of two in mean absolute value
(Proposition, far-field estimate).
-/
theorem mean_abs_centered_le_two_mul (X : ι → ℝ) :
    S.mean (fun i => |X i - S.mean X|) ≤ 2 * S.mean (fun i => |X i|) := by
  calc S.mean (fun i => |X i - S.mean X|)
      ≤ S.mean (fun i => |X i| + |S.mean X|) :=
        S.mean_mono (fun i _ => abs_sub _ _)
    _ = S.mean (fun i => |X i|) + |S.mean X| := by rw [S.mean_add, S.mean_const]
    _ ≤ 2 * S.mean (fun i => |X i|) := by linarith [S.abs_mean_le_mean_abs X]

/-- Finite expectation commutes with an absolutely convergent series, assuming
summability only on the support (Proposition, reconstruction).
-/
theorem mean_tsum {κ : Type*} (X : κ → ι → ℝ)
    (hs : ∀ i ∈ S.s, Summable (fun k => X k i)) :
    S.mean (fun i => ∑' k, X k i) = ∑' k, S.mean (X k) := by
  simp only [mean, ← tsum_mul_left]
  exact (Summable.tsum_finsetSum (fun i hi => (hs i hi).mul_left (S.w i))).symm

/-- The means of a pointwise summable family form a summable series
(Proposition, reconstruction).
-/
theorem summable_mean {κ : Type*} (X : κ → ι → ℝ)
    (hs : ∀ i ∈ S.s, Summable (fun k => X k i)) : Summable (fun k => S.mean (X k)) :=
  summable_sum (fun i hi => (hs i hi).mul_left (S.w i))

/-- Mean absolute value of a convergent series is bounded by the series of
mean absolute values (Proposition, far-field estimate).
-/
theorem mean_abs_tsum_le {κ : Type*} (X : κ → ι → ℝ)
    (hs : ∀ i ∈ S.s, Summable (fun k => X k i)) :
    S.mean (fun i => |∑' k, X k i|) ≤ ∑' k, S.mean (fun i => |X k i|) := by
  calc S.mean (fun i => |∑' k, X k i|) ≤ S.mean (fun i => ∑' k, |X k i|) := by
        apply S.mean_mono
        intro i hi
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hs i hi).norm
    _ = ∑' k, S.mean (fun i => |X k i|) :=
      S.mean_tsum _ (fun i hi => (hs i hi).abs)

/-- Division by a deterministic constant commutes with a finite mean
(Proposition, geometric weights).
-/
theorem mean_div_const (X : ι → ℝ) (a : ℝ) :
    S.mean (fun i => X i / a) = S.mean X / a := by
  simpa only [div_eq_mul_inv, mul_comm] using S.mean_const_mul a⁻¹ X

/-- Centering a convergent series and taking mean absolute value is bounded by
the sum of the individual centered costs.
-/
theorem mean_abs_centered_tsum_le {κ : Type*} (X : κ → ι → ℝ)
    (hs : ∀ i ∈ S.s, Summable (fun k => X k i)) :
    S.mean (fun i => |(∑' k, X k i) - S.mean (fun i => ∑' k, X k i)|) ≤
      ∑' k, S.mean (fun i => |X k i - S.mean (X k)|) := by
  have hm := S.summable_mean X hs
  have hc : ∀ i ∈ S.s, Summable (fun k => X k i - S.mean (X k)) :=
    fun i hi => (hs i hi).sub hm
  calc S.mean (fun i => |(∑' k, X k i) - S.mean (fun i => ∑' k, X k i)|)
      = S.mean (fun i => |∑' k, (X k i - S.mean (X k))|) := by
        apply S.mean_congr
        intro i hi
        rw [(hs i hi).tsum_sub hm, S.mean_tsum X hs]
    _ ≤ ∑' k, S.mean (fun i => |X k i - S.mean (X k)|) :=
      S.mean_abs_tsum_le _ hc

/-- A nonnegative deterministic denominator factors out of the centered mean
absolute deviation.
-/
theorem mean_abs_centered_div (X : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    S.mean (fun i => |X i / a - S.mean (fun i => X i / a)|) =
      S.mean (fun i => |X i - S.mean X|) / a := by
  rw [S.mean_div_const]
  simp only [← sub_div, abs_div, abs_of_nonneg ha]
  exact S.mean_div_const _ _

/-- A common variance bound controls the entropy of an integer vector, with the
paper's coefficient `1/2` and absolute additive constant six.
-/
theorem H_intVector_le_of_variance_bound {M : ℕ} (Z : ι → Fin M → ℤ) {V : ℝ}
    (hV : 0 ≤ V) (hvar : ∀ j, S.variance (fun i => (Z i j : ℝ)) ≤ V) :
    S.H Z ≤ M * (logb 2 (V + 1) / 2 + 6) := by
  have hcoord (j : Fin M) : S.H (fun i => Z i j) ≤ logb 2 (V + 1) / 2 + 6 := by
    refine (S.H_int_le_half_log_variance_add_six (fun i => Z i j)).trans ?_
    have hv := S.variance_nonneg (fun i => (Z i j : ℝ))
    have hlog := logb_le_logb one_lt_two (by linarith :
      0 < S.variance (fun i => (Z i j : ℝ)) + 1) (by linarith : 0 < V + 1)
    have h := hlog.mpr (add_le_add (hvar j) le_rfl)
    linarith
  have h := S.H_pi_le_sum Z
  have hsum : (∑ j : Fin M, S.H (fun i => Z i j) * log 2) ≤
      ∑ _j : Fin M, (logb 2 (V + 1) / 2 + 6) * log 2 :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcoord j) log_two_pos'.le
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact le_of_mul_le_mul_right (by nlinarith) log_two_pos'

end Sample

/-- The near-field entropy estimate (4.12) follows directly from a common
single-shift remainder variance bound, in the same finite sample framework. -/
theorem nearRemainder_entropy_le (S : Sample ℤ) (f : ℕ → ℤ) (L : ℕ) (y : ℝ) (M : ℕ)
    {V : ℝ} (hV : 0 ≤ V)
    (hvar : ∀ r : ℕ, 1 ≤ r → r ≤ M →
      S.variance (fun n => arithmeticRemainder f L y (n + r)) ≤ V) :
    S.H (nearRemainder f L y M) ≤ M * (logb 2 (V + 1) / 2 + 6) := by
  apply S.H_intVector_le_of_variance_bound _ hV
  intro j
  simpa only [nearRemainder, integerRemainder_cast] using
    hvar (j.val + 1) (Nat.succ_pos _) j.isLt

end LambertDigits.Averages
