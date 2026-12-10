import LambertDigits.Certificates.E2CalculationMarks

/-! A finite prime update evaluated by valuation atoms rather than by all
possible local mark labels. The integer recurrence is exactly unchanged. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- Sum a finite natural histogram against a test function without materializing
all possible labels up to C. -/
theorem e2NatHistogram_sum (C H : ℕ) (label weight : Fin H → ℕ) (g : ℕ → ℕ) :
    (∑ s : Fin (C + 1), (∑ v : Fin H, if label v = s.val then weight v else 0) * g s.val) =
      ∑ v : Fin H, if label v ≤ C then weight v * g (label v) else 0 := by
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  simp_rw [ite_mul, zero_mul]
  have hi (s : Fin (C + 1)) :
      (if label v = s.val then weight v * g s.val else 0) =
        (if s.val = label v then weight v * g s.val else 0) := by
    by_cases h : label v = s.val
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hi]
  rw [e2Sum_nat_select C (fun s => weight v * g s.val) (label v)]
  simp [e2NatAt]

/-- The existing multiplication kernel on a local histogram can be evaluated
with one term per underlying valuation. -/
theorem e2MulFast_histogram (C H : ℕ) (label weight : Fin H → ℕ)
    (right : Fin (C + 1) → ℕ) (n : ℕ) :
    e2MulFast C (fun s => ∑ v : Fin H, if label v = s.val then weight v else 0) right n =
      ∑ v : Fin H,
        if label v ≤ C ∧ 0 < label v ∧ n % label v = 0 then
          weight v * e2NatAt C right (n / label v) else 0 := by
  calc
    _ = ∑ s : Fin (C + 1),
        (∑ v : Fin H, if label v = s.val then weight v else 0) *
          (if 0 < s.val ∧ n % s.val = 0 then e2NatAt C right (n / s.val) else 0) := by
      unfold e2MulFast
      apply sum_congr rfl
      intro s hs
      split_ifs <;> simp
    _ = ∑ v : Fin H, if label v ≤ C then
        weight v * (if 0 < label v ∧ n % label v = 0 then e2NatAt C right (n / label v) else 0)
        else 0 := e2NatHistogram_sum C H label weight
          (fun m => if 0 < m ∧ n % m = 0 then e2NatAt C right (n / m) else 0)
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      split_ifs <;> simp_all

/-- Exactly the original prime step, but its work per output state is proportional to
H instead of C+1. Odd-part tables may be substituted before closed decide tests. -/
def e2PrimeStepFast (S C p H : ℕ) (right : Fin (C + 1) → ℕ)
    (a : Fin (C + 1)) : ℕ :=
  (∑ v : Fin H,
    if ordCompl[2] (v.val + 1) ≤ C ∧ 0 < ordCompl[2] (v.val + 1) ∧
        a.val % ordCompl[2] (v.val + 1) = 0 then
      (S * (p - 1) / p ^ (v.val + 1)) *
        e2NatAt C right (a.val / ordCompl[2] (v.val + 1))
    else 0) / S

theorem e2PrimeStepFast_eq (S C p H : ℕ) (right : Fin (C + 1) → ℕ) :
    e2PrimeStepFast S C p H right =
      e2RoundedMul S C (e2LocalRoundedPrime S C p H) right := by
  funext a
  unfold e2PrimeStepFast e2RoundedMul e2LocalRoundedPrime
  rw [e2MulFast_histogram]

#print axioms e2PrimeStepFast_eq

end LambertDigits.Certificates
