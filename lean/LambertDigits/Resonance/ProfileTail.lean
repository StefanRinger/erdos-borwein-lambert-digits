import LambertDigits.Resonance.ProfileEnvelope
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SignedSeriesWords

/-! # Signed tails under a nonnegative envelope -/

noncomputable section
open Filter
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.Normality.Divergence
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Digits.Foundation.Resonant

variable {a B : ℕ} {u : ℕ → ℤ}

theorem summable_of_envelope (d : MStarDataDiv a) (hB : 2 ≤ B)
    (hdom : ∀ n : ℕ, 2 ≤ n → |(u n : ℝ)| ≤ (d.coeff n : ℝ)) :
    Summable (fun n : ℕ => (u n : ℝ) / (B : ℝ) ^ n) := by
  have hs := summableSignedSeries hB (show IsMStarDiv a d.coeff from ⟨d, fun _ _ => rfl⟩)
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ (B : ℝ) ^ n by positivity)]
  exact div_le_div_of_nonneg_right (hdom n hn) (pow_nonneg (Nat.cast_nonneg B) _)

theorem farTail_le_envelope (d : MStarDataDiv a) (hB : 2 ≤ B)
    (hdom : ∀ n : ℕ, 2 ≤ n → |(u n : ℝ)| ≤ (d.coeff n : ℝ))
    (m J : ℕ) (hJ : 1 ≤ J) :
    |signedSeriesFarTail u B m J| ≤ |signedSeriesFarTail d.coeff B m J| := by
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have hs := summableSignedSeries hB (show IsMStarDiv a d.coeff from ⟨d, fun _ _ => rfl⟩)
  have hu := summable_of_envelope d hB hdom
  have hnorm := (summable_realFarTail_terms hb hu m J).norm
  unfold signedSeriesFarTail
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hnorm).trans
  apply le_trans _ (le_abs_self _)
  apply Summable.tsum_le_tsum _ hnorm (summable_realFarTail_terms hb hs m J)
  intro q
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ (B : ℝ) ^ (J + q + 1) by positivity)]
  exact div_le_div_of_nonneg_right (hdom _ (by omega)) (pow_nonneg (Nat.cast_nonneg B) _)

end LambertDigits.Resonance.Lattice
