import LambertDigits.NumberFields.Binary.TwistedIdeals.EulerTerms
import LambertDigits.NumberFields.Binary.TwistedIdeals.SignedGeometric

/-! # Exact signed local factors of the genuine twisted ideal series -/
noncomputable section
open LambertDigits.Applications.Classical Finset
open scoped Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]
variable {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)

def twistedPrimeRatio (s : ℝ) (p : ℕ) : ℝ :=
  realCharacter χ (p : ZMod q) * (p : ℝ) ^ (-s)

include hχ

theorem twistedPrimeRatio_abs_le (s : ℝ) (p : ℕ) :
    |twistedPrimeRatio χ s p| ≤ (p : ℝ) ^ (-s) := by
  rw [twistedPrimeRatio, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    (realCharacter_abs_le_one χ hχ _)

theorem twistedPrimeRatio_abs_lt_one {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    |twistedPrimeRatio χ s p| < 1 :=
  (twistedPrimeRatio_abs_le χ hχ s p).trans_lt (prime_neg_rpow_lt_one hs hp)

theorem twistedDirichletTerm_prime_pow (s : ℝ) (p v : ℕ) :
    twistedDirichletTerm K χ s (p ^ v) =
      (idealNormCount K (p ^ v) : ℝ) * (twistedPrimeRatio χ s p) ^ v := by
  rw [twistedDirichletTerm, realCharacter_nat_pow χ hχ,
    idealNormDirichletTerm_prime_pow]
  simp only [twistedPrimeRatio, mul_pow]
  ring

theorem twistedEulerFactor_hasSum_product {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    HasSum (fun v : ℕ => twistedDirichletTerm K χ s (p ^ v))
      (∏ i : Fin (idealPrimeNumber K p),
        (1 - twistedPrimeRatio χ s p ^ idealPrimeWeights K p i)⁻¹) := by
  apply (hasSum_signedWeightedExactGenerating (idealPrimeWeights K p)
    (idealPrimeWeights_pos K p) (twistedPrimeRatio_abs_lt_one χ hχ hs hp)).congr_fun
  intro v
  rw [twistedDirichletTerm_prime_pow K χ hχ,
    idealNormCount_prime_pow_eq_weightedExactVectorCount K hp]

theorem twistedEulerFactor_eq_prod {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    twistedEulerFactor K χ s p = ∏ i : Fin (idealPrimeNumber K p),
      (1 - twistedPrimeRatio χ s p ^ idealPrimeWeights K p i)⁻¹ :=
  (twistedEulerFactor_hasSum_product K χ hχ hs hp).tsum_eq

theorem twistedPrimeRatio_pow_lt_one {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime)
    {f : ℕ} (hf : 0 < f) : twistedPrimeRatio χ s p ^ f < 1 := by
  apply (le_abs_self _).trans_lt
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) (twistedPrimeRatio_abs_lt_one χ hχ hs hp) (Nat.ne_of_gt hf)

theorem twistedEulerFactor_pos {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    0 < twistedEulerFactor K χ s p := by
  rw [twistedEulerFactor_eq_prod K χ hχ hs hp]
  exact Finset.prod_pos (fun i _ => inv_pos.mpr (sub_pos.mpr
    (twistedPrimeRatio_pow_lt_one χ hχ hs hp (idealPrimeWeights_pos K p i))))

def twistedLocalLog (s : ℝ) (p : ℕ) : ℝ :=
  ∑ i : Fin (idealPrimeNumber K p),
    -Real.log (1 - twistedPrimeRatio χ s p ^ idealPrimeWeights K p i)

theorem twistedEulerFactor_log_eq {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    Real.log (twistedEulerFactor K χ s p) = twistedLocalLog K χ s p := by
  rw [twistedEulerFactor_eq_prod K χ hχ hs hp,
    Real.log_prod (fun i _ => inv_ne_zero (sub_ne_zero.mpr
      (twistedPrimeRatio_pow_lt_one χ hχ hs hp (idealPrimeWeights_pos K p i)).ne'))]
  simp only [twistedLocalLog, Real.log_inv]

end LambertDigits.NumberFields.Binary.TwistedIdeals
