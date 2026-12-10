

import LambertDigits.Applications.Extensions.Assumptions
import LambertDigits.Applications.Extensions.LambertCombinationLocals
import LambertDigits.Applications.Natural.LambertSeries
import LambertDigits.Applications.Natural.DivisorClassification
import LambertDigits.Applications.Classical.QLogNormalization

noncomputable section
open scoped BigOperators
namespace LambertDigits.Applications.Extensions
open LambertDigits.Applications.Classical LambertDigits.Resonance.ZeroBlocks LambertDigits.Binary

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), literal EB at a
signed real argument. It is not replaced by a normality-equivalent number. -/
def signedErdosBorwein (q : ℝ) : ℝ :=
  ∑' n : ℕ+, 1 / (q ^ (n : ℕ) - 1)

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the original
q-logarithm normalization L_q(w), with w-1 as its expansion parameter. -/
def qLogarithm (q w : ℝ) : ℝ :=
  ∑' n : ℕ+, (-1 : ℝ) ^ ((n : ℕ) - 1) * (w - 1) ^ (n : ℕ) /
    (q ^ (n : ℕ) - 1)

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), consistency at two. -/
theorem qLogarithmTwo (q : ℝ) : qLogarithm q 2 = qLogTwo q := by
  norm_num [qLogarithm, qLogTwo]

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the whole
nondegenerate integer combination at either sign. -/
theorem signedLambertNondegenerateNormalIff
    (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (hexpansion : SignedLambertExpansionInput
      signedLambertCoefficient signedErdosBorwein qLogTwo)
    (negative : Bool) {B : ℕ} (hB : 2 ≤ B) (c1 c2 : ℤ)
    (hzero : c1 + c2 ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      ((c1 : ℝ) * signedErdosBorwein (if negative then -(B : ℝ) else (B : ℝ)) +
        (c2 : ℝ) * qLogTwo (if negative then -(B : ℝ) else (B : ℝ))) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  rw [← hexpansion negative B hB c1 c2]
  exact signedLambertCoefficientNormalIff hAS negative hB c1 c2 hzero

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the exact signed
geometric identity used in the exceptional zero-value case. -/
theorem signedErdosBorweinDifference {B : ℕ} (hB : 2 ≤ B) (q : ℝ)
    (hq : q = (B : ℝ) ∨ q = -(B : ℝ)) :
    signedErdosBorwein q - qLogTwo q =
      2 * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2) := by
  have hB2 : 2 ≤ B ^ 2 := hB.trans (Nat.le_self_pow (by decide : 2 ≠ 0) B)
  have hqabs : 1 < |q| := by
    rcases hq with rfl | rfl <;>
      simpa only [abs_neg, abs_of_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ (B : ℝ))] using
        (show (1 : ℝ) < B by exact_mod_cast (by omega : 1 < B))
  have hq2 : q ^ 2 = ((B ^ 2 : ℕ) : ℝ) := by
    rcases hq with rfl | rfl <;> simp
  have hterm (n : ℕ+) :
      1 / (q ^ (n : ℕ) - 1) = 1 / (q ^ (n : ℕ) + 1) +
        2 * (1 / (((B ^ 2 : ℕ) : ℝ) ^ (n : ℕ) - 1)) := by
    have hpow : 1 < |q ^ (n : ℕ)| := by
      simpa only [abs_pow] using one_lt_pow₀ hqabs (Nat.ne_of_gt n.pos)
    have hm : q ^ (n : ℕ) - 1 ≠ 0 := by
      intro hz
      have he : q ^ (n : ℕ) = 1 := by linarith
      simpa [he] using hpow
    have hp : q ^ (n : ℕ) + 1 ≠ 0 := by
      intro hz
      have he : q ^ (n : ℕ) = -1 := by linarith
      simpa [he] using hpow
    have hsq : ((B ^ 2 : ℕ) : ℝ) ^ (n : ℕ) = (q ^ (n : ℕ)) ^ 2 := by
      rw [← hq2, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hsq]
    have hs : (q ^ (n : ℕ)) ^ 2 - 1 ≠ 0 := by
      rw [show (q ^ (n : ℕ)) ^ 2 - 1 =
        (q ^ (n : ℕ) - 1) * (q ^ (n : ℕ) + 1) by ring]
      exact mul_ne_zero hm hp
    field_simp
    <;> ring
  have hsplus := summable_plusLambertValueAt_terms hqabs
  have hssquare := (LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms hB2).mul_left (2 : ℝ)
  have heq : signedErdosBorwein q = plusLambertValueAt q +
      2 * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2) := by
    unfold signedErdosBorwein
    simp_rw [hterm]
    rw [hsplus.tsum_add hssquare, tsum_mul_left]
    rfl
  rw [qLogTwo_eq_plusLambertValueAt_of_one_lt_abs hqabs, heq]
  ring

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), squaring an integer
base preserves the property of being a positive power of two. -/
theorem notPowerTwoSquareIff {B : ℕ} (hB : 2 ≤ B) :
    (¬ ∃ r : ℕ, 1 ≤ r ∧ B ^ 2 = 2 ^ r) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  constructor
  · intro hn ⟨r, hr, hBr⟩
    apply hn
    refine ⟨r * 2, by omega, ?_⟩
    rw [hBr, pow_mul]
  · intro hn ⟨r, hr, hBr⟩
    have hi : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent 2 B := by
      simpa only [pow_one] using
        (independent_power_iff_not_power (c := 2) (t := 1)
          (by norm_num) (by norm_num) hB two_isPrimitiveBase).mpr hn
    exact hi r 2 (by omega) (by norm_num) hBr.symm

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the degenerate
local value c1+c2=0 is handled by the actual identity 2*c1*EB(B^2). -/
theorem signedLambertDegenerateNormalIff
    (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (haffine : RationalAffineNormalTransfer) (hpower : PowerBaseNormalTransfer)
    {B : ℕ} (hB : 2 ≤ B) (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ))
    (c1 c2 : ℤ) (hnontrivial : c1 ≠ 0 ∨ c2 ≠ 0) (hzero : c1 + c2 = 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      ((c1 : ℝ) * signedErdosBorwein q + (c2 : ℝ) * qLogTwo q) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  have hc1 : c1 ≠ 0 := by omega
  have hc2 : c2 = -c1 := by omega
  have hvalue : (c1 : ℝ) * signedErdosBorwein q + (c2 : ℝ) * qLogTwo q =
      ((2 * c1 : ℤ) : ℝ) * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2) := by
    calc
      _ = (c1 : ℝ) * (signedErdosBorwein q - qLogTwo q) := by
        rw [hc2, Int.cast_neg]
        ring
      _ = (c1 : ℝ) * (2 * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2)) := by
        rw [signedErdosBorweinDifference hB q hq]
      _ = _ := by push_cast; ring
  rw [hvalue]
  have hscale := haffine B hB (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2))
    ((2 * c1 : ℤ) : ℚ) 0 (by exact_mod_cast mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) hc1)
  simp only [Rat.cast_zero, add_zero, Rat.cast_intCast] at hscale
  rw [hscale, ← hpower B 2 hB (by norm_num),
    LambertDigits.Applications.Natural.erdosBorweinNormalIff hAS (B ^ 2)
      (hB.trans (Nat.le_self_pow (by decide : 2 ≠ 0) B)), notPowerTwoSquareIff hB]

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the full literal
target retained for later assembly. This definition asserts no proof. -/
def SignedLambertRemark : Prop :=
  ∀ (B : ℕ), 2 ≤ B → ∀ (q : ℝ), (q = (B : ℝ) ∨ q = -(B : ℝ)) →
    (∀ c1 c2 : ℚ, (c1 ≠ 0 ∨ c2 ≠ 0) →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        ((c1 : ℝ) * signedErdosBorwein q + (c2 : ℝ) * qLogarithm q 2) ↔
        ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r)) ∧
    (∀ r : ℕ,
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (qLogarithm q (1 - (q ^ r)⁻¹)) ↔
        ¬ ∃ s : ℕ, 1 ≤ s ∧ B = 2 ^ s) ∧
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (qLogarithm q (1 + (q ^ r)⁻¹)) ↔
        ¬ ∃ s : ℕ, 1 ≤ s ∧ B = 2 ^ s)) ∧
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ+, (Real.sinh ((n : ℕ) * Real.log (B : ℝ)))⁻¹) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r)

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.qLogarithmTwo
#print axioms LambertDigits.Applications.Extensions.signedLambertNondegenerateNormalIff
#print axioms LambertDigits.Applications.Extensions.signedErdosBorweinDifference
#print axioms LambertDigits.Applications.Extensions.notPowerTwoSquareIff
#print axioms LambertDigits.Applications.Extensions.signedLambertDegenerateNormalIff
