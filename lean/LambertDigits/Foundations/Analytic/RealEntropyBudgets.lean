import LambertDigits.Foundations.Analytic.RealAPReadEntropy
import LambertDigits.Foundations.Analytic.RealCapPrimeBudget

/-! explicit scalar budgets for the literal
the corresponding statement estimate. These small inequalities do not change the arithmetic
source, the signed records, or the real scale.
-/
noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Resonance.ZeroBlocks LambertDigits.Normality.Divergence
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Normality.Divergence.Exponential.APMoments
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the coefficient of log nu in bits. -/
def realRemainderLogConstant {a : ℕ} (d : MStarDataDiv a) (C : ℝ) : ℝ :=
  (2 + log (5 + C) + 4 * log 2 + log (8 * d.majorantBase ^ 2 : ℕ)) / log 2

/-- Paper: lem:Frest (Lemma F.3), a fixed cap coefficient in bits. -/
def realRemainderCapConstant : ℝ :=
  (2 * log 4 + 2) * (log 3 + 1) / log 2

/-- Paper: lem:Frest (Lemma F.3), a bounded geometric mean incurs bounded entropy. -/
theorem realGeometricEntropyLe {mu b : ℝ} (hmu : 0 < mu) (hbound : mu ≤ b) :
    natMeanEntropyBound mu ≤ log (b + 1) + 1 := by
  apply (natMeanEntropyBound_le_log_add_one hmu).trans
  have hl : log (mu + 1) ≤ log (b + 1) :=
    log_le_log (by linarith) (by linarith)
  linarith

/-- Paper: lem:Frest (Lemma F.3), positivity of the original payload entropy coefficient. -/
theorem realRepeatedPayloadLogNonneg {a : ℕ} (d : MStarDataDiv a) :
    0 ≤ log (8 * d.majorantBase ^ 2 : ℕ) := by
  apply log_nonneg
  have hk : 1 ≤ d.majorantBase := by have := d.two_le_majorantBase; omega
  exact_mod_cast (show 1 ≤ 8 * d.majorantBase ^ 2 by
    nlinarith [one_le_pow₀ hk (n := 2)])

/-- Paper: lem:Frest (Lemma F.3), the explicit final entropy coefficients are positive. -/
theorem realRemainderConstantsPos {a : ℕ} (d : MStarDataDiv a) {C : ℝ} (hC : 0 ≤ C) :
    0 < realRemainderLogConstant d C ∧ 0 < realRemainderCapConstant := by
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have h5 : 0 ≤ log (5 + C) := log_nonneg (by linarith)
  have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  have h3 : 0 ≤ log (3 : ℝ) := log_nonneg (by norm_num)
  have hp := realRepeatedPayloadLogNonneg d
  unfold realRemainderLogConstant realRemainderCapConstant
  constructor <;> positivity

/-- Paper: lem:Frest (Lemma F.3), all original large-record costs fit in C4 log nu. -/
theorem realLargeRecordLogBudget {a Q D X : ℕ} {N nu C : ℝ}
    (d : MStarDataDiv a) (hN : 0 ≤ N) (hD : 0 < D)
    (hC : 0 ≤ C) (hnu : 1 ≤ nu) (hlognu : 1 ≤ log nu)
    (hrepeated : realRepeatedMomentBound N Q D X ≤ 1) :
    realLargeRecordEntropyBudget d N Q D X (log (5 * nu + C) + 3 * log 2) ≤
      (realRemainderLogConstant d C * log 2) * log nu := by
  have hmu := realRepeatedMomentBoundPos hN hD Q X
  have hgeo := realGeometricEntropyLe hmu hrepeated
  have hp := realRepeatedPayloadLogNonneg d
  have hm := mul_le_mul_of_nonneg_right hrepeated hp
  have hnupos : 0 < nu := by linarith
  have h5 : 0 < 5 + C := by linarith
  have hlog : log (5 * nu + C) ≤ log nu + log (5 + C) := by
    have hb : 5 * nu + C ≤ nu * (5 + C) := by nlinarith
    have hh := log_le_log (by nlinarith : 0 < 5 * nu + C) hb
    rw [log_mul hnupos.ne' h5.ne'] at hh
    exact hh
  have hc : 0 ≤ log (5 + C) := log_nonneg (by linarith)
  have h2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hpay : 0 ≤ log (5 + C) + 4 * log 2 + 1 + log (8 * d.majorantBase ^ 2 : ℕ) := by
    positivity
  have habsorb := mul_nonneg hpay (sub_nonneg.mpr hlognu)
  have hlog2 : log (2 : ℝ) ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold realLargeRecordEntropyBudget realRemainderLogConstant
  rw [div_mul_cancel₀ _ hlog2]
  norm_num at hgeo hm
  nlinarith

/-- Paper: lem:Frest (Lemma F.3), the rare cap budget has the displayed logarithmic rate. -/
theorem realSmallRecordLogBudget {N : ℝ} {Q D X : ℕ}
    (hN : 0 ≤ N) (hD : 2 ≤ D)
    (hsmall : realSmallResidualMomentBound N Q X ≤ 2) :
    (((smallPrimeWindow D).card : ℝ) / D) *
      natMeanEntropyBound (realSmallResidualMomentBound N Q X) ≤
      (realRemainderCapConstant * log 2) / log (D : ℝ) := by
  have hmu := realSmallResidualMomentBoundPos hN Q X
  have hgeo := realGeometricEntropyLe hmu hsmall
  have hgeo' : natMeanEntropyBound (realSmallResidualMomentBound N Q X) ≤ log 3 + 1 := by
    norm_num at hgeo
    exact hgeo
  have hlog3 : 0 ≤ log (3 : ℝ) + 1 :=
    add_nonneg (log_nonneg (by norm_num)) zero_le_one
  have hlogD : 0 < log (D : ℝ) := log_pos (by exact_mod_cast (show 1 < D by omega))
  have hlog4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  have hprod := mul_le_mul (smallPrimeCountLogBudget hD) hgeo'
    (natMeanEntropyBound_nonneg hmu) (by positivity)
  have hlog2 : log (2 : ℝ) ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold realRemainderCapConstant
  rw [div_mul_cancel₀ _ hlog2]
  convert hprod using 1 <;> ring

end LambertDigits.Foundations.Analytic
