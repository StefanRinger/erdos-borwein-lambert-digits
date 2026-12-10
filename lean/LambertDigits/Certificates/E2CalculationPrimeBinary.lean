import LambertDigits.Certificates.E2CalculationBinarySums
import LambertDigits.Certificates.E2CalculationPrimeFast

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- The proved valuation-only update, with a balanced summation tree. -/
def e2PrimeStepBinary (S C p k : ℕ) (right : Fin (C + 1) → ℕ)
    (a : Fin (C + 1)) : ℕ :=
  (e2BinaryFinSum k (fun v =>
    if ordCompl[2] (v.val + 1) ≤ C ∧ 0 < ordCompl[2] (v.val + 1) ∧
        a.val % ordCompl[2] (v.val + 1) = 0 then
      (S * (p - 1) / p ^ (v.val + 1)) *
        e2NatAt C right (a.val / ordCompl[2] (v.val + 1))
    else 0)) / S

theorem e2PrimeStepBinary_eq (S C p k : ℕ) (right : Fin (C + 1) → ℕ) :
    e2PrimeStepBinary S C p k right = e2PrimeStepFast S C p (2^k) right := by
  funext a
  unfold e2PrimeStepBinary e2PrimeStepFast
  rw [e2BinaryFinSum_eq]

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.e2PrimeStepBinary_eq
