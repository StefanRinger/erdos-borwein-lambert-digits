import LambertDigits.Digits.Laws.MarksDensitiesExistence
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.IndependentSymmetric

/-! Exact finite prime-valuation histogram used by the E(2) certificate.
The valuation cutoff discards mass and never renormalizes it. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- Exact geometric mass for valuation `v` at prime `p`. -/
def e2LocalPrimeWeight (p v : ℕ) : ℚ :=
  ((p - 1 : ℕ) : ℚ) / (p : ℚ) ^ (v + 1)

/-- The product of odd divisor factors for one finite valuation tuple. -/
def e2PrimeTupleMark (S : Finset ℕ) (H : ℕ) (v : ↥S → Fin H) : ℕ :=
  ∏ p : ↥S, ordCompl[2] ((v p : ℕ) + 1)

/-- Exact unnormalized lower mark histogram: each prime valuation is below `H`.
No huge integer period is evaluated in this definition. -/
def e2LowerMarkMass (S : Finset ℕ) (H u : ℕ) : ℚ :=
  ∑ v : ↥S → Fin H,
    if e2PrimeTupleMark S H v = u then
      ∏ p : ↥S, e2LocalPrimeWeight p.val (v p).val
    else 0

theorem e2LocalPrimeWeight_nonneg (p v : ℕ) :
    0 ≤ e2LocalPrimeWeight p v := by
  unfold e2LocalPrimeWeight
  positivity

theorem e2LowerMarkMass_nonneg (S : Finset ℕ) (H u : ℕ) :
    0 ≤ e2LowerMarkMass S H u := by
  unfold e2LowerMarkMass
  apply sum_nonneg
  intro v hv
  split_ifs
  · exact prod_nonneg fun p _ => e2LocalPrimeWeight_nonneg p.val (v p).val
  · exact le_rfl

end LambertDigits.Certificates
