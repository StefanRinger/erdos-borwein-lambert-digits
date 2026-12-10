import LambertDigits.NumberFields.Binary.SignedPhase
import LambertDigits.NumberFields.Binary.Law.CaseIIArcs

/-! # The genuine half-arc phase as a product of the signed marks

The products are ordinary complex products. Their period average is
therefore the square of the mean, so zero mean suffices directly.
-/
noncomputable section
open LambertDigits.Collision
namespace LambertDigits.NumberFields.Binary.Law
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Case II: for slope one the literal integer
defect has exactly the product of the two original sign factors.
-/
theorem caseIIHalfPhase_eq_sign_product (n b : ℕ) :
    ePhase ((originalPairDefect d 1 n b : ℝ) / 2) =
      (-1 : ℂ) ^ (d.exponent n + n) * (-1 : ℂ) ^ (d.exponent (n + b) + (n + b)) := by
  have harg : (originalPairDefect d 1 n b : ℝ) / 2 =
      (1 / 2 : ℝ) * ((d.exponent (n + b) : ℝ) - (d.exponent n + b : ℕ)) := by
    unfold originalPairDefect
    push_cast
    ring
  rw [harg, ePhase_half_nat_difference, ← pow_add]
  have he : d.exponent n + n + (d.exponent (n + b) + (n + b)) =
      d.exponent (n + b) + (d.exponent n + b) + 2 * n := by omega
  rw [he]
  norm_num [pow_add, pow_mul]

/-- The actual signed pair uses the two original marks and the exact
half-frequency factor; the identity permits arbitrary complex marks. -/
theorem caseIISignedMarkedPair_eq (T : ℤ → ℂ) (n b : ℕ) :
    d.signedMarkedTest T n * d.signedMarkedTest T (n + b) =
      (T (d.unitMark n) * T (d.unitMark (n + b))) *
        ePhase ((originalPairDefect d 1 n b : ℝ) / 2) := by
  rw [caseIIHalfPhase_eq_sign_product]
  unfold PartiallyActiveData.signedMarkedTest
  ring

#print axioms caseIIHalfPhase_eq_sign_product
#print axioms caseIISignedMarkedPair_eq
end LambertDigits.NumberFields.Binary.Law
