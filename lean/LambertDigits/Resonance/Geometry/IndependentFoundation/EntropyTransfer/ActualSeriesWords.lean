import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ASeriesBuffer
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ActualWordCodeBridge

/-!
# Actual infinite coefficient-series words and the finite tail entropy loss

The arithmetic series has natural-number coefficients and an explicit
summability hypothesis. Its integer prefix is removed exactly. The
truncated value and the untouched infinite far tail therefore generate
the actual ordinary orbit word. A common small-tail event then transfers
the truncated vector entropy to that actual vector, with one binary
carry per coordinate. No equality of proxy codes is assumed.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Real LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

def truncatedSeriesTail (g : ℕ → ℕ) (B n J : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 J, (g (n+j) : ℝ)/(B : ℝ)^j

/-- The positive-index coefficient series, with no index-zero term. -/
def positiveCoefficientSeries (g : ℕ → ℕ) (B : ℕ) : ℝ :=
  ∑' j : ℕ, (g (j+1) : ℝ)/(B : ℝ)^(j+1)

theorem seriesValue_eq_zero_add_positive {g : ℕ → ℕ} {B : ℕ}
    (hB : 2 ≤ B) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n)) :
    seriesValue g B = (g 0 : ℝ)+positiveCoefficientSeries g B := by
  have h := scaled_seriesValue_eq_prefix_add_tail hB hs 0
  simpa only [pow_zero, one_mul, seriesPrefix, zero_add, sum_range_one,
    Nat.sub_self, Nat.pow_zero, mul_one, seriesTail, positiveCoefficientSeries] using h

theorem orbitWord_seriesValue_eq_positive {g : ℕ → ℕ} {B : ℕ}
    (hB : 2 ≤ B) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (L n : ℕ) :
    orbitWord (by omega : 0 < B) L (seriesValue g B) n =
      orbitWord (by omega : 0 < B) L (positiveCoefficientSeries g B) n := by
  apply Fin.ext
  change wordCode B L ((B : ℝ)^n*seriesValue g B) =
    wordCode B L ((B : ℝ)^n*positiveCoefficientSeries g B)
  rw [seriesValue_eq_zero_add_positive hB hs, mul_add]
  have hi : (B : ℝ)^n*(g 0 : ℝ) = ((B^n*g 0 : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hi]
  simp only [wordCode, Int.fract_natCast_add]

theorem orbitWord_series_eq_truncated_add_far {g : ℕ → ℕ} {B : ℕ}
    (hB : 2 ≤ B) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (L n J : ℕ) :
    orbitWord (by omega : 0 < B) L (seriesValue g B) n =
      wordCodeFin (by omega : 0 < B) L
        (truncatedSeriesTail g B n J+aSeriesFarTail g B n J) := by
  apply Fin.ext
  change wordCode B L ((B : ℝ)^n*seriesValue g B) =
    wordCode B L (truncatedSeriesTail g B n J+aSeriesFarTail g B n J)
  unfold wordCode
  rw [fract_scaled_seriesValue_eq_fract_tail hB hs,
    seriesTail_eq_near_add_far hB hs]
  rfl

/-- The actual positive-index series has exactly the truncated-plus-far
word, with the integer prefix removed by the preceding identity. -/
theorem orbitWord_positiveSeries_eq_truncated_add_far {g : ℕ → ℕ} {B : ℕ}
    (hB : 2 ≤ B) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (L n J : ℕ) :
    orbitWord (by omega : 0 < B) L (positiveCoefficientSeries g B) n =
      wordCodeFin (by omega : 0 < B) L
        (truncatedSeriesTail g B n J+aSeriesFarTail g B n J) := by
  rw [← orbitWord_seriesValue_eq_positive hB hs]
  exact orbitWord_series_eq_truncated_add_far hB hs L n J

namespace Sample

/-- Actual finite entropy transfer to an infinite coefficient series.
The only tail input is a uniform bound on one explicit common good event;
nonnegativity and the infinite-series/code identity are proved internally. -/
theorem H_truncatedSeriesWords_le_actual {ι : Type*} (S : Sample ι)
    {B m : ℕ} (hB : 2 ≤ B) (g : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (L J : ℕ) (index : ι → Fin m → ℕ)
    (E : ι → Prop) [DecidablePred E]
    (htail : ∀ i ∈ S.s, ¬E i → ∀ d,
      aSeriesFarTail g B (index i d) J < 1/(B : ℝ)^L) :
    S.H (fun i d => wordCodeFin (by omega : 0 < B) L
        (truncatedSeriesTail g B (index i d) J)) ≤
      S.H (fun i d => orbitWord (by omega : 0 < B) L
        (positiveCoefficientSeries g B) (index i d)) +
        (m : ℝ)*log 2+log 2+
        (∑ i ∈ S.s with E i, S.w i)*((m : ℝ)*(L : ℝ)*log B) := by
  have hB0 : 0 < B := by omega
  have ht : ∀ i ∈ S.s, ¬E i → ∀ d,
      0 ≤ aSeriesFarTail g B (index i d) J ∧
        aSeriesFarTail g B (index i d) J < 1/((B^L : ℕ) : ℝ) := by
    intro i hi hE d
    exact ⟨aSeriesFarTail_nonneg g B _ _, by simpa only [Nat.cast_pow] using htail i hi hE d⟩
  have h := S.H_circleWords_le_true_plus_small_tail (pow_pos hB0 L)
    (fun i d => truncatedSeriesTail g B (index i d) J)
    (fun i d => aSeriesFarTail g B (index i d) J) E ht
  have htrunc := congrArg S.H (funext fun i => funext fun d =>
    (wordCodeFin_eq_circleCodeFin hB0 L (truncatedSeriesTail g B (index i d) J)).symm)
  have hactual := congrArg S.H (funext fun i => funext fun d =>
    (wordCodeFin_eq_circleCodeFin hB0 L
      (truncatedSeriesTail g B (index i d) J+aSeriesFarTail g B (index i d) J)).symm.trans
        (orbitWord_positiveSeries_eq_truncated_add_far hB hs L (index i d) J).symm)
  rw [htrunc, hactual] at h
  simpa only [Nat.cast_pow, Real.log_pow, mul_assoc] using h

end Sample
end
end LambertDigits.Digits.Foundation.EntropyTransfer
