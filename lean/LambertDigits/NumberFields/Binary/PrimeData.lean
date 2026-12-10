import LambertDigits.NumberFields.Binary.FieldGroup
import LambertDigits.NumberFields.Binary.Distance.Data

/-! # The actual prime exponent data, including ramified primes

the finite prime colors are the actual first
two-adic exponents of the ideal-divisor coefficients. Ramified primes
retain these values and change none of the proved class densities.
-/

noncomputable section
open Finset LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical
open scoped Classical NumberField BigOperators
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- The identity exponent is the actual field-degree parameter. -/
theorem field_degree_eq (h : HasBinaryValues K) :
    Module.finrank ℚ K + 1 = 2 ^ (fieldBinaryAction K h).m := by
  simpa only [fieldRoots_fintypeCard] using (fieldBinaryAction K h).degree_eq.symm

/-- Every first local exponent, also at ramified primes, obeys the same bound. -/
theorem field_localExponent_le (h : HasBinaryValues K) {p : ℕ} (hp : p.Prime) :
    localExponent K p 1 ≤ (fieldBinaryAction K h).m := by
  simpa only [mul_one] using (local_factor_bounds K (field_degree_eq K h) hp 1).2.1

/-- The actual prime color; values at nonprimes are irrelevant and set to zero. -/
def fieldPrimeColor (h : HasBinaryValues K) (p : ℕ) : Fin ((fieldBinaryAction K h).m + 1) :=
  if hp : p.Prime then ⟨localExponent K p 1, Nat.lt_succ_of_le (field_localExponent_le K h hp)⟩
  else 0

@[simp] theorem fieldPrimeColor_val (h : HasBinaryValues K) {p : ℕ} (hp : p.Prime) :
    (fieldPrimeColor K h p).val = localExponent K p 1 := by
  simp only [fieldPrimeColor, dif_pos hp]

/-- Actual ramified colors preserve the exact group Mertens coefficients. -/
theorem fieldPrimeColor_mertens (h : HasBinaryValues K)
    (j : Fin ((fieldBinaryAction K h).m + 1)) :
    LambertDigits.Resonance.ZeroBlocks.ActiveMertens {p | p.Prime ∧ fieldPrimeColor K h p = j}
      ((fieldBinaryAction K h).exponentDistribution j) := by
  rw [BinaryActionData.exponentDistribution_eq_fixedPointDistribution]
  apply activeMertens_of_primeAbelBound
  apply primeAbelBound_finite_change
    (primeCountClass (idealRootPrimeCount K) ((fieldBinaryAction K h).countIndex j))
    _ (idealRamifiedPrimes K) _
  · intro p hp
    have hc : ((p : ℕ) ∈ fieldExponentClass K h j) ↔
        (p : ℕ) ∈ primeCountClass (idealRootPrimeCount K) ((fieldBinaryAction K h).countIndex j) := by
      rw [fieldExponentClass_eq]
      simp only [Set.mem_setOf_eq, hp, not_false_eq_true, and_true]
    have he : ((p : ℕ) ∈ primeCountClass (idealRootPrimeCount K)
        ((fieldBinaryAction K h).countIndex j)) ↔ localExponent K p 1 = j.val := by
      simpa only [fieldExponentClass, Set.mem_setOf_eq, p.property, hp,
        not_false_eq_true, true_and] using hc.symm
    rw [he]
    simp only [Set.mem_setOf_eq, p.property, true_and, Fin.ext_iff,
      fieldPrimeColor_val K h p.property]
  · exact idealRootPrimeClass_abelBound K _

/-- a closed distance input for the actual number field.
-/
def fieldExponentPrimeData (h : HasBinaryValues K) :
    Distance.ExponentPrimeData (fieldBinaryAction K h).m where
  color := fieldPrimeColor K h
  density := (fieldBinaryAction K h).exponentDistribution
  density_nonneg := (fieldBinaryAction K h).exponentDistribution_nonneg
  density_total := (fieldBinaryAction K h).distribution_total
  mertens := fieldPrimeColor_mertens K h

#print axioms fieldPrimeColor_mertens
end LambertDigits.NumberFields.Binary
