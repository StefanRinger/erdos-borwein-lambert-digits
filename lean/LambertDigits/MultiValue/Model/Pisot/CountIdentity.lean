import LambertDigits.MultiValue.Model.Pisot.Source

/-! Exact class-filtered arithmetic counts on signed offsets. -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Resonance.ZeroBlocks
open scoped Classical BigOperators

namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ}

/-- the color vector counts divisibility separately in
each original prime class at the literal signed offset.
-/
theorem multiplicative_actual_count_eq_filter (d : MultiValueData a)
    (Y n : ℕ) (t : ↥(multiplicativeShifts d Y)) (b : Fin rank) :
    multiplicativeActualCount d Y n (t, b) =
      ((multiplicativeClassPrimes d Y b).filter
        (fun p : ℕ => (p : ℤ) ∣ (n : ℤ) + t.val)).card := by
  unfold multiplicativeActualCount LambertDigits.Sieve.PrimeClasses.fullColorCount
  simp_rw [multiplicative_prime_color_eq_iff]
  rw [Finset.sum_coe_sort (multiplicativePrimes d Y)
    (fun p : ℕ => if p ∈ d.P b then
      (if (p : ℤ) ∣ (n : ℤ) + t.val then (1 : ℕ) else 0) else 0),
    ← Finset.sum_filter]
  simp only [Finset.sum_boole, multiplicativeClassPrimes,
    MultiValueData.classWindowPrimes]
  rfl

#print axioms multiplicative_actual_count_eq_filter
end LambertDigits.MultiValue.Model.Pisot
