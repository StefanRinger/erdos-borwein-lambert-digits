import LambertDigits.Arithmetic.Model.DivisorDensityBasis.DensityBasic
import LambertDigits.Arithmetic.Model.ModelData

/-!
# Literal identification of the imported octave density

Both densities count the same union of divisibility classes over the
same full lcm period. Both also count the zero class. No asymptotic
density identification is needed.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Arithmetic.Model

/-- Our modulus and the Mathlib name use the same lcm definition. -/
theorem divisor_modulus_eq_lcm_upto (D : ℕ) : divisorModulus D = Nat.lcmUpto D := rfl

/-- The half-interval condition is exactly the event from the imported base module. -/
theorem divisor_density_event_iff (D n : ℕ) :
    (∃ d ∈ Ioc (D / 2) D, d ∣ n) ↔ LambertDigits.Averages.octaveHit D n := by
  simp only [LambertDigits.Averages.octaveHit, mem_Ioc, and_assoc]

/-- Exact equality for every D, without a limit or an error term. -/
theorem divisor_density_eq_octave_density (D : ℕ) :
    divisorDensity D = LambertDigits.Averages.octaveDensity D := by
  have hf : ((range (Nat.lcmUpto D)).filter
      (fun n => ∃ d ∈ Ioc (D / 2) D, d ∣ n)) =
      (range (Nat.lcmUpto D)).filter
        (fun n => ∃ d, D / 2 < d ∧ d ≤ D ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_Ioc, and_assoc]
  unfold divisorDensity LambertDigits.Averages.octaveDensity
  rw [divisor_modulus_eq_lcm_upto, hf]

#print axioms divisor_density_eq_octave_density

end LambertDigits.Arithmetic.Model
