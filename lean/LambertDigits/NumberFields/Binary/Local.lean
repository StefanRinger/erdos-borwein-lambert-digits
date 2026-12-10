import LambertDigits.NumberFields.Ideals.UnramifiedFrobenius
import LambertDigits.NumberFields.Galois.GaloisLocal
import LambertDigits.NumberFields.Ideals.IdealPrimeValues

/-! # The actual binary local data of an arbitrary number field

All local values, including those
at ramified primes, are the genuine ideal-divisor coefficients. The
first factors at unramified primes are powers of two precisely under
the root-action binary hypothesis.
-/

noncomputable section
open Finset LambertDigits.Applications.Classical
open scoped Classical NumberField BigOperators
namespace LambertDigits.NumberFields.Binary

variable (K : Type*) [Field K] [NumberField K]

/-- every active root-action value is a power of two.
The inactive value one is automatically the zeroth power.
-/
def HasBinaryValues : Prop :=
  ∀ v ∈ LambertDigits.NumberFields.Ideals.valueSet K, ∃ e : ℕ, v = 2 ^ e

/-- The actual local two-adic exponent, for every prime and valuation. -/
abbrev localExponent : ℕ → ℕ → ℕ := LambertDigits.NumberFields.Galois.galoisLocalExponent K

/-- The actual positive odd local factor, for every prime and valuation. -/
abbrev localUnit : ℕ → ℕ → ℕ := LambertDigits.NumberFields.Galois.galoisLocalUnitNat K

/-- the identity root permutation forces the
actual field degree to be one less than a power of two.
-/
theorem binary_degree (h : HasBinaryValues K) :
    ∃ m : ℕ, 0 < m ∧ Module.finrank ℚ K + 1 = 2 ^ m := by
  obtain ⟨m, hm⟩ := h _ (LambertDigits.NumberFields.Ideals.degree_add_one_mem_valueSet K)
  have hd := Module.finrank_pos (R := ℚ) (M := K)
  refine ⟨m, ?_, by omega⟩
  by_contra hn
  have hz : m = 0 := by omega
  simp [hz] at hm
  omega

/-- the full root formulation and active-value
formulation of the binary hypothesis are equivalent.
-/
theorem binary_values_iff_root_powers : HasBinaryValues K ↔
    ∀ σ : LambertDigits.NumberFields.Ideals.FieldGaloisGroup K,
      ∃ e : ℕ, 1 + LambertDigits.NumberFields.Ideals.rootFixedCount (LambertDigits.NumberFields.Ideals.fieldPolynomial K) σ = 2 ^ e := by
  constructor
  · intro h σ
    by_cases hz : LambertDigits.NumberFields.Ideals.rootFixedCount (LambertDigits.NumberFields.Ideals.fieldPolynomial K) σ = 0
    · exact ⟨0, by simp [hz]⟩
    · apply h
      exact LambertDigits.NumberFields.Ideals.mem_activeRootValues.mpr ⟨σ, by omega, rfl⟩
  · intro h v hv
    obtain ⟨σ, _, rfl⟩ := LambertDigits.NumberFields.Ideals.mem_activeRootValues.mp hv
    exact h σ

/-- exact factorization and both actual local bounds.
-/
theorem local_factor_bounds {m p : ℕ}
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ m) (hp : p.Prime) (v : ℕ) :
    idealDivisorCount K (p ^ v) = 2 ^ localExponent K p v * localUnit K p v ∧
      localExponent K p v ≤ m * v ∧
      1 ≤ localUnit K p v ∧ localUnit K p v ≤ (1 + v) ^ Module.finrank ℚ K := by
  exact ⟨LambertDigits.NumberFields.Galois.galois_local_factor K p v,
    LambertDigits.NumberFields.Galois.galois_exponent_le K hdegree hp,
    LambertDigits.NumberFields.Galois.galois_local_unit_pos K hp v,
    by simpa only [Nat.add_comm v 1] using LambertDigits.NumberFields.Galois.galois_local_unit_le K hp v⟩

/-- Every unramified first local value is the actual root Frobenius value. -/
theorem prime_value_eq_frobenius (p : Nat.Primes)
    (hp : (p : ℕ) ∉ idealRamifiedPrimes K) :
    idealDivisorCount K p =
      1 + LambertDigits.NumberFields.Ideals.rootFixedCount (LambertDigits.NumberFields.Ideals.fieldPolynomial K)
        (LambertDigits.NumberFields.Ideals.fieldFrobenius K p) := by
  rw [LambertDigits.NumberFields.Ideals.idealDivisorCount_prime K p.property,
    LambertDigits.NumberFields.Ideals.idealNormCount_prime_eq_rootFixedCount_of_unramified K p hp]

/-- The binary hypothesis controls every unramified prime, including
all index primes of the chosen primitive order. -/
theorem unramified_prime_power (h : HasBinaryValues K) (p : Nat.Primes)
    (hp : (p : ℕ) ∉ idealRamifiedPrimes K) :
    ∃ e : ℕ, idealDivisorCount K p = 2 ^ e := by
  rw [prime_value_eq_frobenius K p hp]
  exact (binary_values_iff_root_powers K).mp h _

/-- the odd local factor is exactly one at all
unramified simple prime factors.
-/
theorem unramified_local_unit_one (h : HasBinaryValues K) (p : Nat.Primes)
    (hp : (p : ℕ) ∉ idealRamifiedPrimes K) : localUnit K p 1 = 1 := by
  obtain ⟨e, he⟩ := unramified_prime_power K h p hp
  simp only [localUnit, LambertDigits.NumberFields.Galois.galoisLocalUnitNat, pow_one, he,
    Nat.ordCompl_self_pow Nat.prime_two]

/-- The actual exponent of the ideal-divisor coefficient. -/
def exponent (n : ℕ) : ℕ := (idealDivisorCount K n).factorization 2

/-- The actual odd part of the ideal-divisor coefficient. -/
def unitMark (n : ℕ) : ℕ := ordCompl[2] (idealDivisorCount K n)

/-- The actual integer coefficient is reconstructed exactly, with no
replacement of exceptional factors. -/
theorem coefficient_factor (n : ℕ) :
    idealDivisorCount K n = 2 ^ exponent K n * unitMark K n :=
  (Nat.ordProj_mul_ordCompl_eq_self (idealDivisorCount K n) 2).symm

theorem unitMark_pos {n : ℕ} (hn : 0 < n) : 0 < unitMark K n :=
  Nat.ordCompl_pos 2 (idealDivisorCount_pos K hn).ne'

theorem unitMark_coprime {n : ℕ} (hn : 0 < n) : (unitMark K n).Coprime 2 :=
  (Nat.coprime_ordCompl Nat.prime_two (idealDivisorCount_pos K hn).ne').symm

#print axioms binary_values_iff_root_powers
#print axioms local_factor_bounds
#print axioms unramified_local_unit_one
end LambertDigits.NumberFields.Binary
