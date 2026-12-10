import LambertDigits.Rates.APEntropyTransfer

/-! The original signed infinite series retains its literal common-tail event. -/
noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical
namespace LambertDigits.Rates

theorem meanDyadicLetterDeficit_le_signedTruncation {B ell D Y Q : ℕ}
    (hB : 2 ≤ B) (hell : 0 < ell) (hD : 0 < D) (hY : 2 ≤ Y)
    (hQ : 0 < Q) (hN : 2 * Q ≤ D * Y) (g : ℕ → ℤ)
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n))
    (J : ℕ) (E : ℕ → ℕ → Prop)
    (htail : ∀ s ∈ range Q, ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (D * Y) Q s,
      ¬E s n → ∀ r : ↥(Ioc (D / 2) D),
        |signedSeriesFarTail g B (ceilIndex r n) J| < 1 / (B : ℝ) ^ ell) :
    meanDyadicLetterDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries g B)) B ell D Y ≤
      logb 2 B * (averageAPSignedTruncatedCeilingDeficit (by omega : 0 < B) g ell J D (D * Y) Q +
        averageAPBadProbability E (D * Y) Q + (Q : ℝ) / (D * Y : ℕ) +
          2 * (D : ℝ) / (D * Y : ℕ)) + (logb 2 3 + 3) / ell := by
  have h1 := meanDyadicLetterDeficit_le_APJoint hB hell hD hY hQ hN (integerCoefficientSeries g B)
  have h2 := averageAPJointDeficit_le_signedTruncated_add_tail hB hell hD hQ hN g hs J E htail
  have h3 := signedJointTailFlagCost_le hB hell hD
  have hm := mul_le_mul_of_nonneg_left h2 (digit_entropy_pos hB).le
  have hf := mul_le_mul_of_nonneg_left h3 (digit_entropy_pos hB).le
  have he : logb 2 (B : ℝ) * ((log 3 + log 2) / ((ell : ℝ) * log B)) =
      (logb 2 3 + 1) / ell := by
    have hb : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (show 1 < B by omega))
    have h2 : 0 < log (2 : ℝ) := log_pos one_lt_two
    unfold logb
    field_simp
    <;> ring
  rw [he] at hf
  have hb : 0 < logb 2 B := digit_entropy_pos hB
  ring_nf at h1 hm hf ⊢
  linarith

end LambertDigits.Rates

#print axioms LambertDigits.Rates.meanDyadicLetterDeficit_le_signedTruncation
