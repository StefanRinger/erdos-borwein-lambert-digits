import LambertDigits.NumberFields.Binary.TwistedIdeals.EulerFactors
import LambertDigits.NumberFields.Binary.TwistedIdeals.SignedLog
import LambertDigits.Applications.Classical.IdealsEulerLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # The uniform logarithmic remainder of the actual twisted Euler product -/
noncomputable section
open LambertDigits.Applications.Classical Finset
open scoped Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]
variable {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
include hχ

theorem twistedPrimeRatio_abs_le_half {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    |twistedPrimeRatio χ s p| ≤ 1 / 2 :=
  (twistedPrimeRatio_abs_le χ hχ s p).trans (prime_rpow_neg_pos_le_half hp hs).2

theorem twistedLocalLog_abs_le_degree {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    |twistedLocalLog K χ s p| ≤ (Module.finrank ℚ K : ℝ) := by
  have hhalf := twistedPrimeRatio_abs_le_half χ hχ hp hs
  calc
    _ ≤ ∑ i : Fin (idealPrimeNumber K p),
        |-Real.log (1 - twistedPrimeRatio χ s p ^ idealPrimeWeights K p i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (idealPrimeNumber K p), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hpow : |twistedPrimeRatio χ s p ^ idealPrimeWeights K p i| ≤ 1 / 2 := by
        rw [abs_pow]
        exact (pow_le_of_le_one (abs_nonneg _) (by linarith)
          (Nat.ne_of_gt (idealPrimeWeights_pos K p i))).trans hhalf
      exact (abs_negLog_one_sub_le hpow).trans (by linarith)
    _ = idealPrimeNumber K p := by simp
    _ ≤ Module.finrank ℚ K := Nat.cast_le.mpr (idealPrimeNumber_le_degree K hp)

theorem twistedLocalLog_first_error {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    |twistedLocalLog K χ s p - realCharacter χ (p : ZMod q) * idealLocalFirstTerm K s p| ≤
      (2 * Module.finrank ℚ K : ℝ) * ((p : ℝ) ^ (-s)) ^ 2 := by
  have hhalf := twistedPrimeRatio_abs_le_half χ hχ hp hs
  have hsq : twistedPrimeRatio χ s p ^ 2 ≤ ((p : ℝ) ^ (-s)) ^ 2 := by
    rw [← sq_abs (twistedPrimeRatio χ s p)]
    exact pow_le_pow_left₀ (abs_nonneg _) (twistedPrimeRatio_abs_le χ hχ s p) _
  have heq : realCharacter χ (p : ZMod q) * idealLocalFirstTerm K s p =
      ∑ i : Fin (idealPrimeNumber K p),
        if idealPrimeWeights K p i = 1 then twistedPrimeRatio χ s p else 0 := by
    simp only [idealLocalFirstTerm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [twistedPrimeRatio]
  rw [heq, twistedLocalLog, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin (idealPrimeNumber K p),
        |-Real.log (1 - twistedPrimeRatio χ s p ^ idealPrimeWeights K p i) -
          (if idealPrimeWeights K p i = 1 then twistedPrimeRatio χ s p else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (idealPrimeNumber K p), 2 * ((p : ℝ) ^ (-s)) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (signed_negLog_pow_error hhalf (idealPrimeWeights_pos K p i)).trans
        (mul_le_mul_of_nonneg_left hsq (by norm_num))
    _ = (2 * idealPrimeNumber K p : ℝ) * ((p : ℝ) ^ (-s)) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hh := Nat.cast_le (α := ℝ).mpr (idealPrimeNumber_le_degree K hp)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (sq_nonneg _)

def twistedSplitPrimeTerm (s : ℝ) (p : Nat.Primes) : ℝ :=
  if (p : ℕ) ∈ idealCompletelySplitPrimes K
  then realCharacter χ ((p : ℕ) : ZMod q) * ((p : ℕ) : ℝ) ^ (-s) else 0

theorem twistedSplitPrimeTerm_summable {s : ℝ} (hs : 1 < s) :
    Summable (twistedSplitPrimeTerm K χ s) := by
  apply (idealSplitPrimeTerm_summable K hs).of_norm_bounded
  intro p
  simp only [twistedSplitPrimeTerm, Real.norm_eq_abs]
  split_ifs
  · exact twistedPrimeRatio_abs_le χ hχ s p
  · simp

theorem twistedLocalLog_error_majorant [IsGalois ℚ K] (p : Nat.Primes)
    {s : ℝ} (hs : 1 ≤ s) :
    |twistedLocalLog K χ s p - (Module.finrank ℚ K : ℝ) * twistedSplitPrimeTerm K χ s p| ≤
      idealPrimeLogMajorant K p := by
  by_cases hram : (p : ℕ) ∈ idealRamifiedPrimes K
  · have hnotsplit : (p : ℕ) ∉ idealCompletelySplitPrimes K := fun h => h.2.1 hram
    rw [twistedSplitPrimeTerm, if_neg hnotsplit, mul_zero, sub_zero]
    apply (twistedLocalLog_abs_le_degree K χ hχ p.2 hs).trans
    simp only [idealPrimeLogMajorant, if_pos hram]
    exact le_add_of_nonneg_left (by positivity)
  · have heq : (Module.finrank ℚ K : ℝ) * twistedSplitPrimeTerm K χ s p =
        realCharacter χ ((p : ℕ) : ZMod q) * idealLocalFirstTerm K s p := by
      rw [idealLocalFirstTerm_galois K p.2 hram]
      unfold twistedSplitPrimeTerm
      split_ifs <;> ring
    rw [heq]
    apply (twistedLocalLog_first_error K χ hχ p.2 hs).trans
    simp only [idealPrimeLogMajorant, if_neg hram, add_zero]
    exact mul_le_mul_of_nonneg_left (prime_rpow_neg_sq_le p.2 hs) (by positivity)

theorem twistedLocalLog_summable [IsGalois ℚ K] {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => twistedLocalLog K χ s p) := by
  have herr : Summable (fun p : Nat.Primes => twistedLocalLog K χ s p -
      (Module.finrank ℚ K : ℝ) * twistedSplitPrimeTerm K χ s p) := by
    apply (idealPrimeLogMajorant_summable K).of_norm_bounded
    intro p
    simpa only [Real.norm_eq_abs] using twistedLocalLog_error_majorant K χ hχ p hs.le
  exact (herr.add ((twistedSplitPrimeTerm_summable K χ hχ hs).mul_left
    (Module.finrank ℚ K : ℝ))).congr (fun p => sub_add_cancel _ _)

theorem twistedRealSeries_eq_exp_log [IsGalois ℚ K] {s : ℝ} (hs : 1 < s) :
    twistedRealSeries K χ s = Real.exp (∑' p : Nat.Primes, twistedLocalLog K χ s p) := by
  have hsum : HasSum (fun p : Nat.Primes => Real.log (twistedEulerFactor K χ s p))
      (∑' p : Nat.Primes, twistedLocalLog K χ s p) := by
    apply (twistedLocalLog_summable K χ hχ hs).hasSum.congr_fun
    intro p
    exact twistedEulerFactor_log_eq K χ hχ hs p.2
  exact (twistedRealSeries_eulerProduct K χ hχ hs).unique
    (Real.hasProd_of_hasSum_log (fun p : Nat.Primes => twistedEulerFactor_pos K χ hχ hs p.2) hsum)

theorem twistedRealSeries_pos [IsGalois ℚ K] {s : ℝ} (hs : 1 < s) :
    0 < twistedRealSeries K χ s := by
  rw [twistedRealSeries_eq_exp_log K χ hχ hs]
  exact Real.exp_pos _

theorem twistedRealSeries_log_eq [IsGalois ℚ K] {s : ℝ} (hs : 1 < s) :
    Real.log (twistedRealSeries K χ s) = ∑' p : Nat.Primes, twistedLocalLog K χ s p := by
  rw [twistedRealSeries_eq_exp_log K χ hχ hs, Real.log_exp]

theorem twistedRealSeries_log_split_error [IsGalois ℚ K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 < s →
      |Real.log (twistedRealSeries K χ s) - (Module.finrank ℚ K : ℝ) *
        (∑' p : Nat.Primes, twistedSplitPrimeTerm K χ s p)| ≤ C := by
  refine ⟨∑' p : Nat.Primes, idealPrimeLogMajorant K p,
    tsum_nonneg (idealPrimeLogMajorant_nonneg K), ?_⟩
  intro s hs
  have hh := tsum_of_norm_bounded
    (f := fun p : Nat.Primes => twistedLocalLog K χ s p -
      (Module.finrank ℚ K : ℝ) * twistedSplitPrimeTerm K χ s p)
    (idealPrimeLogMajorant_summable K).hasSum
    (fun p => (by simpa only [Real.norm_eq_abs] using twistedLocalLog_error_majorant K χ hχ p hs.le))
  rw [(twistedLocalLog_summable K χ hχ hs).tsum_sub
    ((twistedSplitPrimeTerm_summable K χ hχ hs).mul_left (Module.finrank ℚ K : ℝ)),
    tsum_mul_left, Real.norm_eq_abs, ← twistedRealSeries_log_eq K χ hχ hs] at hh
  exact hh

end LambertDigits.NumberFields.Binary.TwistedIdeals
