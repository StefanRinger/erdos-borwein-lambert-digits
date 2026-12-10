import LambertDigits.NumberFields.Binary.FieldData
import LambertDigits.NumberFields.Binary.Law.HighFrequencyTests

/-! # Exact multiplicative phase tests of the ideal-divisor coefficients -/
noncomputable section
open Finset LambertDigits.Applications.Classical
open scoped Classical NumberField
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- the actual phase test is one-bounded and multiplicative.
-/
theorem field_phases_one_bounded (h : HasBinaryValues K) {R : ℕ}
    (χ : DirichletCharacter ℂ (2 ^ R)) (θ : ℝ) :
    LambertDigits.Collision.OneBoundedMultiplicative ((fieldData K h).phasesTest χ θ) :=
  (fieldData K h).phases_test_one_bounded_multiplicative χ θ

/-- The prime test has exactly the full local exponent at every unramified prime. -/
theorem field_phases_prime (h : HasBinaryValues K) {R : ℕ}
    (χ : DirichletCharacter ℂ (2 ^ R)) (θ : ℝ) {p : ℕ}
    (hp : p.Prime) (hram : p ∉ idealRamifiedPrimes K) :
    (fieldData K h).phasesTest χ θ p =
      LambertDigits.Collision.ePhase (θ * (((fieldExponentPrimeData K h).color p).val : ℝ)) := by
  rw [(fieldData K h).phases_test_prime χ θ p hp hram]
  change LambertDigits.Collision.ePhase (θ * (localExponent K p 1 : ℝ)) =
    LambertDigits.Collision.ePhase (θ * ((fieldPrimeColor K h p).val : ℝ))
  rw [fieldPrimeColor_val K h hp]

/-- A literal finite-exception threshold supplies the complete prime-window prescription. -/
theorem field_phases_primeValues (h : HasBinaryValues K) {R : ℕ}
    (χ : DirichletCharacter ℂ (2 ^ R)) (A X θ : ℝ)
    (hlarge : (((idealRamifiedPrimes K).sup id : ℕ) : ℝ) ≤ LambertDigits.Collision.lambda X ^ A) :
    (fieldExponentPrimeData K h).PrimeValues A X ((fieldData K h).phasesTest χ θ) θ := by
  intro p hp hlow _
  apply field_phases_prime K h χ θ hp
  intro hram
  have hpmax : p ≤ (idealRamifiedPrimes K).sup id := Finset.le_sup (f := id) hram
  have hple : (p : ℝ) ≤ (idealRamifiedPrimes K).sup id := by exact_mod_cast hpmax
  linarith

#print axioms field_phases_one_bounded
#print axioms field_phases_primeValues
end LambertDigits.NumberFields.Binary
