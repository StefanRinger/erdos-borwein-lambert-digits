

import LambertDigits.Applications.Natural.LambertCoefficients
import LambertDigits.Applications.Natural.FirstClass
import LambertDigits.Applications.Natural.DivisorCoefficients

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Applications.Extensions
open LambertDigits.Binary LambertDigits.Resonance.ZeroBlocks LambertDigits.Applications.Classical

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the literal
exceptional local factor for q=B or q=-B. -/
def signedLambertFactor (negative : Bool) (c1 c2 : ℤ) (v : ℕ) : ℤ :=
  let a := (c1 + c2) + (c1 - c2) * (v : ℤ)
  if negative = true ∧ v = 0 then -a else a

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the entire
integer coefficient at every positive index. -/
def signedLambertCoefficient (negative : Bool) (c1 c2 : ℤ) (n : ℕ) : ℤ :=
  signedLambertFactor negative c1 c2 (n.factorization 2) * oddDivisorProduct n

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the coefficient
identity uses both summands before applying any normality criterion. -/
theorem signedLambertCoefficientFormula (negative : Bool) (c1 c2 : ℤ)
    {n : ℕ} (hn : 0 < n) :
    signedLambertCoefficient negative c1 c2 n =
      (if negative = true ∧ n.factorization 2 = 0 then (-1 : ℤ) else 1) *
        (c1 * tauCoefficients n + c2 * plusLambertCoeff n) := by
  rw [tauCoefficients_eq_two_factor hn, plusLambertCoeff_eq_local]
  unfold signedLambertCoefficient signedLambertFactor
  split_ifs <;> ring

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), a valid uniform
exponential bound on the exceptional linear factor. -/
theorem signedLambertFactorGrowth (negative : Bool) (c1 c2 : ℤ) (v : ℕ) :
    |(signedLambertFactor negative c1 c2 v : ℝ)| ≤
      max 1 (|((c1 + c2 : ℤ) : ℝ)| + |((c1 - c2 : ℤ) : ℝ)|) * (2 : ℝ) ^ v := by
  have hv : (v : ℝ) + 1 ≤ (2 : ℝ) ^ v := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := v))
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hab : |((c1 + c2 : ℤ) : ℝ) + ((c1 - c2 : ℤ) : ℝ) * v| ≤
      (|((c1 + c2 : ℤ) : ℝ)| + |((c1 - c2 : ℤ) : ℝ)|) * ((v : ℝ) + 1) := by
    calc
      _ ≤ |((c1 + c2 : ℤ) : ℝ)| + |((c1 - c2 : ℤ) : ℝ) * v| := abs_add_le _ _
      _ = |((c1 + c2 : ℤ) : ℝ)| + |((c1 - c2 : ℤ) : ℝ)| * v := by
        rw [abs_mul, abs_of_nonneg hv0]
      _ ≤ _ := by
        nlinarith [mul_nonneg (abs_nonneg (((c1 + c2 : ℤ) : ℝ))) hv0,
          abs_nonneg (((c1 - c2 : ℤ) : ℝ))]
  have hmag : |(signedLambertFactor negative c1 c2 v : ℝ)| =
      |((c1 + c2 : ℤ) : ℝ) + ((c1 - c2 : ℤ) : ℝ) * v| := by
    unfold signedLambertFactor
    split_ifs <;> push_cast <;> simp only [abs_neg]
  rw [hmag]
  exact hab.trans (mul_le_mul
    (le_max_right 1 _ ) hv (by positivity) (le_trans zero_le_one (le_max_left 1 _)))

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), exact all-active
data. The nonzero hypothesis is precisely the exceptional zero value. -/
def signedLambertData (negative : Bool) (c1 c2 : ℤ) (hzero : c1 + c2 ≠ 0) :
    GeneralLocalData (2 ^ 1) :=
  { plusLambertData with
    H := fun _ v => signedLambertFactor negative c1 c2 v
    H_zero := by
      intro p hp
      unfold signedLambertFactor
      simp only [Int.natCast_zero, mul_zero, add_zero]
      split_ifs
      · exact neg_ne_zero.mpr hzero
      · exact hzero
    C := fun _ => max 1 (|((c1 + c2 : ℤ) : ℝ)| + |((c1 - c2 : ℤ) : ℝ)|)
    one_le_C := fun _ _ => le_max_left _ _
    H_growth := by
      intro p hp v
      exact signedLambertFactorGrowth negative c1 c2 v }

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the local-data
coefficient is the true whole-combination coefficient, with no sign removal. -/
theorem signedLambertDataCoefficient (negative : Bool) (c1 c2 : ℤ)
    (hzero : c1 + c2 ≠ 0) (n : ℕ) :
    (signedLambertData negative c1 c2 hzero).coeff n =
      signedLambertCoefficient negative c1 c2 n := by
  simp [GeneralLocalData.coeff, signedLambertData, plusLambertData,
    signedLambertCoefficient, oddDivisorProduct, Finset.sdiff_singleton_eq_erase]

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), all ordinary prime
values remain two, and the exceptional sign is preserved. -/
theorem signedLambertAllActive (negative : Bool) (c1 c2 : ℤ)
    (hzero : c1 + c2 ≠ 0) :
    IsMAllActive 2 (signedLambertCoefficient negative c1 c2) := by
  have hdata := generalData_isMAllActive_of_nonneg
    (signedLambertData negative c1 c2 hzero) (by
      intro p v
      change (0 : ℤ) ≤ (v : ℤ) + 1
      positivity)
  have hcoeff : (signedLambertData negative c1 c2 hzero).coeff =
      signedLambertCoefficient negative c1 c2 := by
    funext n
    exact signedLambertDataCoefficient negative c1 c2 hzero n
  rw [hcoeff] at hdata
  simpa only [pow_one] using hdata

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), classification of
the entire coefficient series in the nondegenerate local-factor case. -/
theorem signedLambertCoefficientNormalIff (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (negative : Bool) {B : ℕ} (hB : 2 ≤ B) (c1 c2 : ℤ)
    (hzero : c1 + c2 ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (seriesValue B (signedLambertCoefficient negative c1 c2)) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  exact LambertDigits.Resonance.Natural.allActivePhaseDiagram_from_AS hAS
    (c := 2) (t := 1) (by norm_num) (by norm_num) two_isPrimitiveBase hB
    (by simpa only [pow_one] using signedLambertAllActive negative c1 c2 hzero)

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.signedLambertCoefficientFormula
#print axioms LambertDigits.Applications.Extensions.signedLambertFactorGrowth
#print axioms LambertDigits.Applications.Extensions.signedLambertDataCoefficient
#print axioms LambertDigits.Applications.Extensions.signedLambertAllActive
#print axioms LambertDigits.Applications.Extensions.signedLambertCoefficientNormalIff
