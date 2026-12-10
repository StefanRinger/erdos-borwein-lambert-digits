import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.PhaseEuler
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.Reconstruction
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.PhaseGrid

/-!
# Exact prime factorization of the arithmetic phase

The original corner phases are infinite geometric sums of finite prime-divisor
sums. Absolute summability permits both finite interchanges. The resulting
character is exactly the product of the local factors used by the band CRT,
without any approximation or modification of the arithmetic phase.
-/

open Finset

namespace LambertDigits.Averages

/-- Multiplying a corner weight by a bounded observable preserves summability
(Proposition, phase reconstruction).
-/
theorem summable_cornerPhaseWeight_mul {D W ℓ B : ℕ} (hB : 2 ≤ B)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (X : ℕ → ℝ) (K : ℝ)
    (hX : ∀ r, |X r| ≤ K) :
    Summable (fun r => cornerPhaseWeight (B : ℝ) c s r * X r) := by
  have h := (hasSum_cornerPhaseWeight hB c s).summable.mul_left K
  apply h.of_norm_bounded
  intro r
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (cornerPhaseWeight_nonneg (Nat.cast_nonneg B) c s r)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hX r)
    (cornerPhaseWeight_nonneg (Nat.cast_nonneg B) c s r)

/-- A bounded observable may be reindexed between the actual coefficient
sequence and the original corner tails.
-/
theorem tsum_subwindowPhaseCoefficient_mul {D W ℓ B : ℕ} (hB : 2 ≤ B)
    (s : ℤ) (a : SubwindowCorner D W ℓ → ℤ) (X : ℕ → ℝ) (K : ℝ)
    (hX : ∀ r, |X r| ≤ K) :
    (∑' r, subwindowPhaseCoefficient (B : ℝ) s a r * X r) =
      ∑ c, (a c : ℝ) * ∑' j : ℕ, X (cornerShift c s j).toNat / (B : ℝ) ^ (j + 1) := by
  calc
    (∑' r, subwindowPhaseCoefficient (B : ℝ) s a r * X r) =
        ∑' r, ∑ c, (a c : ℝ) * (cornerPhaseWeight (B : ℝ) c s r * X r) := by
      apply tsum_congr
      intro r
      simp only [subwindowPhaseCoefficient, sum_mul, mul_assoc]
    _ = ∑ c, ∑' r, (a c : ℝ) * (cornerPhaseWeight (B : ℝ) c s r * X r) :=
      Summable.tsum_finsetSum (fun c _ =>
        (summable_cornerPhaseWeight_mul hB c s X K hX).mul_left (a c : ℝ))
    _ = _ := by
      apply sum_congr rfl
      intro c _
      rw [tsum_mul_left, tsum_cornerPhaseWeight_mul hB c s X]

/-- The corner phase sum is exactly the coefficient sequence paired with the
same small-prime arithmetic function.
-/
theorem sum_mul_cornerPhase_eq_tsum {D W ℓ B : ℕ} (hB : 2 ≤ B)
    (s n : ℤ) (a : SubwindowCorner D W ℓ → ℤ) (f : ℕ → ℤ) (L : ℕ) (y : ℝ) :
    (∑ c, (a c : ℝ) * cornerPhase B f L y c s n) =
      ∑' r, subwindowPhaseCoefficient (B : ℝ) s a r * smallPrimePart f L y (n + r) := by
  rw [tsum_subwindowPhaseCoefficient_mul hB s a
    (fun r => smallPrimePart f L y (n + r))
    (∑ p ∈ bandPrimes y L, |(f p : ℝ)|)
    (fun r => abs_primeDivisorSum_le_sum_abs _ _ _)]
  apply sum_congr rfl
  intro c _
  congr 1
  apply tsum_congr
  intro j
  rw [Int.toNat_of_nonneg (by linarith [cornerShift_pos c s j])]

/-- A negative residue condition is exactly divisibility of the translated
integer shift.
-/
theorem intCast_eq_neg_natCast_iff_dvd (p r : ℕ) (n : ℤ) :
    (n : ZMod p) = -(r : ZMod p) ↔ (p : ℤ) ∣ n + (r : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_natCast, add_eq_zero_iff_eq_neg]

/-- The residue phase series equals the arithmetic divisibility subseries.
-/
theorem residuePhaseSum_intCast (p : ℕ) (b : ℕ → ℝ) (n : ℤ) :
    residuePhaseSum p b (n : ZMod p) =
      ∑' r, b r * (if (p : ℤ) ∣ n + (r : ℤ) then 1 else 0) := by
  unfold residuePhaseSum
  apply tsum_congr
  intro r
  simp only [intCast_eq_neg_natCast_iff_dvd]
  split_ifs <;> simp

/-- The divisor-selected part of a summable coefficient sequence is summable.
-/
theorem summable_dvd_selected_coefficients (p : ℕ) {b : ℕ → ℝ} (hb : Summable b)
    (n : ℤ) : Summable (fun r => b r * (if (p : ℤ) ∣ n + (r : ℤ) then 1 else 0)) := by
  apply (summable_residuePhaseSum_terms p hb (n : ZMod p)).congr
  intro r
  simp only [intCast_eq_neg_natCast_iff_dvd]
  split_ifs <;> simp

/-- A summable sequence paired with a finite prime-divisor sum separates
exactly into its local residue phases.
-/
theorem tsum_mul_primeDivisorSum {b : ℕ → ℝ} (hb : Summable b)
    (P : Finset ℕ) (c : ℕ → ℝ) (n : ℤ) :
    (∑' r, b r * primeDivisorSum P c (n + r)) =
      ∑ p ∈ P, c p * residuePhaseSum p b (n : ZMod p) := by
  have hs (p : ℕ) : Summable (fun r => b r *
      (c p * (if (p : ℤ) ∣ n + (r : ℤ) then 1 else 0))) := by
    refine ((summable_dvd_selected_coefficients p hb n).mul_left (c p)).congr fun r => ?_
    ring
  simp only [primeDivisorSum, mul_sum]
  rw [Summable.tsum_finsetSum (fun p _ => hs p)]
  apply sum_congr rfl
  intro p _
  rw [residuePhaseSum_intCast, ← tsum_mul_left]
  apply tsum_congr
  intro r
  ring

/-- The original corner phase character is exactly the finite product of the
local factors in Lemma. No truncation of the arithmetic tails is involved.
-/
theorem phaseChar_sum_cornerPhase_eq_prod {D W ℓ B : ℕ} (hB : 2 ≤ B)
    (s n : ℤ) (a : SubwindowCorner D W ℓ → ℤ) (f : ℕ → ℤ) (L : ℕ) (y : ℝ) :
    phaseChar (∑ c, (a c : ℝ) * cornerPhase B f L y c s n) =
      ∏ p : bandPrimes y L,
        primePhase (p : ℕ) (subwindowPhaseCoefficient (B : ℝ) s a) (f p : ℝ)
          (n : ZMod (p : ℕ)) := by
  rw [sum_mul_cornerPhase_eq_tsum hB s n a f L y]
  change phaseChar (∑' r, subwindowPhaseCoefficient (B : ℝ) s a r *
    primeDivisorSum (bandPrimes y L) (fun p => (f p : ℝ)) (n + r)) = _
  rw [tsum_mul_primeDivisorSum (summable_subwindowPhaseCoefficient hB s a), phaseChar_sum]
  exact (prod_coe_sort (bandPrimes y L)
    (fun p => primePhase p (subwindowPhaseCoefficient (B : ℝ) s a)
      (f p : ℝ) (n : ZMod p))).symm

end LambertDigits.Averages
