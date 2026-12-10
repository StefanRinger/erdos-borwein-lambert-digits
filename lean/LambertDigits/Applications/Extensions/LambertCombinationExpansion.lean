

import LambertDigits.Applications.Extensions.LambertCombinations
import LambertDigits.Resonance.ZeroBlocks.Growth

noncomputable section
open scoped BigOperators Classical
namespace LambertDigits.Applications.Extensions
open LambertDigits.Binary LambertDigits.Resonance.ZeroBlocks LambertDigits.Applications.Classical

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the existing
literal plus-Lambert coefficient at the chosen sign of q. -/
def signedPlusCoefficient (negative : Bool) (n : ℕ) : ℤ :=
  if negative then qLogMinusCoeff n else plusLambertCoeff n

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the actual even
subsequence of the ordinary divisor coefficients, without a shifted index. -/
def evenTauCoefficient (n : ℕ) : ℤ :=
  if 2 ∣ n then tauCoefficients (n / 2) else 0

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), exact even local factor. -/
theorem evenTauCoefficientLocal {n : ℕ} (hn : 0 < n) :
    evenTauCoefficient n = (n.factorization 2 : ℤ) * oddDivisorProduct n := by
  by_cases hd : 2 ∣ n
  · simp only [evenTauCoefficient, if_pos hd, tauCoefficients_half_eq hn hd]
  · have hv : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hd
    simp [evenTauCoefficient, hd, hv]

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), coefficient-level
decomposition valid for both signs and even when c1+c2 vanishes. -/
theorem signedLambertCoefficientDecomposition (negative : Bool) (c1 c2 : ℤ)
    {n : ℕ} (hn : 0 < n) :
    signedLambertCoefficient negative c1 c2 n =
      (c1 + c2) * signedPlusCoefficient negative n + (2 * c1) * evenTauCoefficient n := by
  rw [evenTauCoefficientLocal hn]
  cases negative <;> by_cases hv : n.factorization 2 = 0 <;>
    simp [signedLambertCoefficient, signedLambertFactor, signedPlusCoefficient,
      plusLambertCoeff_eq_local, qLogMinusCoeff_eq_local, hv] <;> ring

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the existing
signed plus coefficient series is absolutely summable and has the literal
original q-logarithm as its sum. -/
theorem signedPlusCoefficientHasSum (negative : Bool) {B : ℕ} (hB : 2 ≤ B) :
    HasSum (fun n : ℕ+ => (signedPlusCoefficient negative (n : ℕ) : ℝ) /
        (B : ℝ) ^ (n : ℕ))
      (qLogTwo (if negative then -(B : ℝ) else (B : ℝ))) := by
  have hg : IsMAllActive 2 (signedPlusCoefficient negative) := by
    cases negative
    · exact qLogPlus_isMAllActive
    · exact qLogMinus_isMAllActive
  have hs := (summable_seriesTerms hB hg.isMStar).hasSum
  have hvalue : seriesValue B (signedPlusCoefficient negative) =
      plusLambertValueAt (if negative then -(B : ℝ) else (B : ℝ)) := by
    cases negative
    · exact seriesValue_plusLambertCoeff hB
    · exact seriesValue_qLogMinusCoeff hB
  have hqabs : 2 ≤ |if negative then -(B : ℝ) else (B : ℝ)| := by
    cases negative <;>
      simpa [abs_of_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ (B : ℝ))] using
        (show (2 : ℝ) ≤ B by exact_mod_cast hB)
  rw [qLogTwo_eq_plusLambertValueAt hqabs]
  change HasSum _ (seriesValue B (signedPlusCoefficient negative)) at hs
  rw [hvalue] at hs
  exact hs

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), true natural-index
doubling identifies the even τ series with EB(B²). -/
theorem evenTauHasSum {B : ℕ} (hB : 2 ≤ B) :
    HasSum (fun n : ℕ+ => (evenTauCoefficient (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ))
      (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2)) := by
  have hB2 : 2 ≤ B ^ 2 := hB.trans (Nat.le_self_pow (by decide : 2 ≠ 0) B)
  let F : ℕ → ℝ := fun n => (evenTauCoefficient n : ℝ) / (B : ℝ) ^ n
  have hsum : HasSum
      (fun n : ℕ => (LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℝ) / ((B ^ 2 : ℕ) : ℝ) ^ n)
      (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2)) := by
    rw [← LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue_eq_erdosBorwein hB2]
    exact (LambertDigits.Digits.Foundation.BinaryObstruction.summable_coeffTerms hB2).hasSum
  have hi : Function.Injective (fun n : ℕ => 2 * n) := by
    intro m n h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hz : ∀ n ∉ Set.range (fun k : ℕ => 2 * k), F n = 0 := by
    intro n hn
    have hd : ¬ 2 ∣ n := by
      rintro ⟨k, hk⟩
      exact hn ⟨k, hk.symm⟩
    simp [F, evenTauCoefficient, hd]
  have hfull : HasSum F (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2)) := by
    apply (hi.hasSum_iff hz).mp
    apply hsum.congr_fun
    intro n
    simp [F, evenTauCoefficient, tauCoefficients,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.cast_pow, pow_mul]
  have hzero : F 0 = 0 := by
    simp [F, evenTauCoefficient, tauCoefficients, LambertDigits.Digits.Foundation.BinaryObstruction.tau]
  change HasSum (fun n : ℕ+ => F n) (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2))
  apply hasSum_pnat_iff.mpr
  simpa only [hzero, add_zero] using hfull

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the full coefficient
series is summable for every pair of integer coefficients. -/
theorem signedLambertCoefficientHasSum (negative : Bool) {B : ℕ} (hB : 2 ≤ B)
    (c1 c2 : ℤ) :
    HasSum (fun n : ℕ+ => (signedLambertCoefficient negative c1 c2 (n : ℕ) : ℝ) /
        (B : ℝ) ^ (n : ℕ))
      (((c1 + c2 : ℤ) : ℝ) * qLogTwo (if negative then -(B : ℝ) else (B : ℝ)) +
        ((2 * c1 : ℤ) : ℝ) * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2)) := by
  have hs := ((signedPlusCoefficientHasSum negative hB).mul_left
    (((c1 + c2 : ℤ) : ℝ))).add ((evenTauHasSum hB).mul_left (((2 * c1 : ℤ) : ℝ)))
  apply hs.congr_fun
  intro n
  rw [signedLambertCoefficientDecomposition negative c1 c2 n.pos]
  push_cast
  ring

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the exact series
development of the whole signed combination. No AS, normality, Maxfield,
or power-base transfer premise is needed for this identity. -/
theorem signedLambertExpansion :
    SignedLambertExpansionInput signedLambertCoefficient signedErdosBorwein qLogTwo := by
  intro negative B hB c1 c2
  rw [(signedLambertCoefficientHasSum negative hB c1 c2).tsum_eq]
  let q : ℝ := if negative then -(B : ℝ) else (B : ℝ)
  have hq : q = (B : ℝ) ∨ q = -(B : ℝ) := by
    cases negative <;> simp [q]
  have hdifference := signedErdosBorweinDifference hB q hq
  have hEB : qLogTwo q + 2 * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2) =
      signedErdosBorwein q := by linarith
  change (((c1 + c2 : ℤ) : ℝ) * qLogTwo q +
    ((2 * c1 : ℤ) : ℝ) * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2)) =
      (c1 : ℝ) * signedErdosBorwein q + (c2 : ℝ) * qLogTwo q
  calc
    _ = (c1 : ℝ) * (qLogTwo q + 2 * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2)) +
        (c2 : ℝ) * qLogTwo q := by push_cast; ring
    _ = _ := by rw [hEB]

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the nondegenerate
integer signed-combination branch with its exact series input discharged. -/
theorem signedLambertNondegenerateNormal (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (negative : Bool) {B : ℕ} (hB : 2 ≤ B) (c1 c2 : ℤ)
    (hzero : c1 + c2 ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      ((c1 : ℝ) * signedErdosBorwein (if negative then -(B : ℝ) else (B : ℝ)) +
        (c2 : ℝ) * qLogTwo (if negative then -(B : ℝ) else (B : ℝ))) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r :=
  signedLambertNondegenerateNormalIff hAS signedLambertExpansion negative hB c1 c2 hzero

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.evenTauCoefficientLocal
#print axioms LambertDigits.Applications.Extensions.signedLambertCoefficientDecomposition
#print axioms LambertDigits.Applications.Extensions.signedPlusCoefficientHasSum
#print axioms LambertDigits.Applications.Extensions.evenTauHasSum
#print axioms LambertDigits.Applications.Extensions.signedLambertCoefficientHasSum
#print axioms LambertDigits.Applications.Extensions.signedLambertExpansion
#print axioms LambertDigits.Applications.Extensions.signedLambertNondegenerateNormal
