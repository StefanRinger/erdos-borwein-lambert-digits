import LambertDigits.NumberFields.Binary.ActiveDensity
import LambertDigits.NumberFields.Binary.PrimeData
import LambertDigits.NumberFields.Binary.WeightedFactors

/-! # The actual weighted prime factors of a binary number field

the phase period is the gcd of the actual finite
root-exponent distribution. All higher factors and ramified factors
are retained exactly.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical
open scoped Classical NumberField BigOperators
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- The first local exponent is positive precisely on the active unramified set. -/
theorem field_active_exponent_pos (h : HasBinaryValues K) {p : ℕ}
    (hp : p ∈ idealActivePrimes K) : 0 < localExponent K p 1 := by
  have hu := unramified_local_unit_one K h ⟨p, hp.1⟩ hp.2.1
  have hf := LambertDigits.NumberFields.Galois.galois_local_factor K p 1
  change idealDivisorCount K (p ^ 1) = 2 ^ localExponent K p 1 * localUnit K p 1 at hf
  rw [pow_one, hu, mul_one, idealDivisorCount_prime K hp.1] at hf
  by_contra hn
  have hz : localExponent K p 1 = 0 := by omega
  rw [hz, pow_zero] at hf
  have hc := hp.2.2
  omega

/-- The genuine positive integer prime weight after division by the phase gcd. -/
def fieldPrimeMultiplier (h : HasBinaryValues K) (p : ℕ) : ℕ :=
  localExponent K p 1 / (fieldBinaryAction K h).gcd

theorem fieldPrimeMultiplier_pos (h : HasBinaryValues K) {p : ℕ}
    (hp : p ∈ idealActivePrimes K) : 0 < fieldPrimeMultiplier K h p := by
  apply Nat.div_pos
  · exact Nat.le_of_dvd (field_active_exponent_pos K h hp)
      (field_gcd_dvd_local K h ⟨p, hp.1⟩ hp.2.1)
  · exact (fieldBinaryAction K h).gcd_pos

theorem fieldPrimeMultiplier_le (h : HasBinaryValues K) {p : ℕ}
    (hp : p ∈ idealActivePrimes K) : fieldPrimeMultiplier K h p ≤ (fieldBinaryAction K h).m :=
  (Nat.div_le_self _ _).trans (field_localExponent_le K h hp.1)

theorem fieldPrimeMultiplier_factor (h : HasBinaryValues K) {p : ℕ}
    (hp : p ∈ idealActivePrimes K) :
    (fieldBinaryAction K h).gcd * fieldPrimeMultiplier K h p = localExponent K p 1 :=
  Nat.mul_div_cancel' (field_gcd_dvd_local K h ⟨p, hp.1⟩ hp.2.1)

theorem field_active_value (h : HasBinaryValues K) {p : ℕ}
    (hp : p ∈ idealActivePrimes K) :
    idealDivisorCount K p = (2 ^ (fieldBinaryAction K h).gcd) ^ fieldPrimeMultiplier K h p := by
  have hf := LambertDigits.NumberFields.Galois.galois_local_factor K p 1
  change idealDivisorCount K (p ^ 1) = 2 ^ localExponent K p 1 * localUnit K p 1 at hf
  rw [pow_one, unramified_local_unit_one K h ⟨p, hp.1⟩ hp.2.1, mul_one] at hf
  rw [hf, ← pow_mul, fieldPrimeMultiplier_factor K h hp]

/-- The actual weighted local carrier, with its proved Mertens law. -/
def fieldFactors (h : HasBinaryValues K) :
    Law.PartiallyActiveFactors (2 ^ (fieldBinaryAction K h).gcd) :=
  Law.weightedFactorsOfMultiValue (idealMultiValueData K)
    (by
      have hh := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (fieldBinaryAction K h).gcd_pos
      simpa only [pow_one] using hh)
    (fieldPrimeMultiplier K h) (fieldBinaryAction K h).m
    (by intro p hp; exact fieldPrimeMultiplier_pos K h ((idealMultiValueData_activePrimes K) ▸ hp))
    (by intro p hp; exact fieldPrimeMultiplier_le K h ((idealMultiValueData_activePrimes K) ▸ hp))
    (by
      intro p hp
      change idealDivisorCount K (p ^ 1) = _
      rw [pow_one]
      exact field_active_value K h ((idealMultiValueData_activePrimes K) ▸ hp))
    (activeDensity K) (activeDensity_pos K)
    (by rw [idealMultiValueData_activePrimes]; exact idealActivePrimes_mertens K)

@[simp] theorem fieldFactors_localFactor (h : HasBinaryValues K) (p v : ℕ) :
    (fieldFactors K h).localFactor p v = (idealDivisorCount K (p ^ v) : ℤ) := by
  simp [Law.PartiallyActiveFactors.localFactor, fieldFactors,
    Law.weightedFactorsOfMultiValue, idealMultiValueData]

theorem fieldFactors_coeff (h : HasBinaryValues K) {n : ℕ} (hn : 0 < n) :
    (fieldFactors K h).coeff n = idealDivisorCoefficients K n := by
  change (idealMultiValueData K).coeff n = _
  exact idealMultiValueData_coeff K hn

#print axioms fieldFactors
#print axioms fieldFactors_coeff
end LambertDigits.NumberFields.Binary
