import LambertDigits.Applications.Classical.IdealsMStar
import LambertDigits.Applications.Classical.IdealsMertens
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Actual local Galois data for the binary resonance case

All statements use the actual ideal counting functions. No abelianity
is assumed. The Mertens asymptotic is taken from the existing pole proof;
the local decomposition uses the 2-adic valuation.
-/

noncomputable section
open Filter Finset
open scoped NumberField Topology BigOperators Classical
universe u

namespace LambertDigits.NumberFields.Galois

variable (K : Type u) [Field K] [NumberField K]

/-- The 2-adic valuation of the local ideal divisor coefficient. -/
def galoisLocalExponent (p v : ℕ) : ℕ :=
  (LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v)).factorization 2

/-- The actual positive odd part of the local coefficient. -/
def galoisLocalUnitNat (p v : ℕ) : ℕ :=
  ordCompl[2] (LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v))

def galoisLocalUnit (p v : ℕ) : ℤ := (galoisLocalUnitNat K p v : ℤ)

theorem galois_local_positive {p : ℕ} (hp : p.Prime) (v : ℕ) :
    0 < LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v) :=
  LambertDigits.Applications.Classical.idealDivisorCount_pos K (pow_pos hp.pos v)

theorem galois_local_polynomial {p : ℕ} (hp : p.Prime) (v : ℕ) :
    LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v) ≤
      (v + 1) ^ Module.finrank ℚ K := by
  exact (LambertDigits.Applications.Classical.idealDivisorCount_prime_pow_bounds_of_normEquivalences K
    (LambertDigits.Applications.Classical.actualIdealPrimeNormEquivalences K) hp v).2.1.trans
    (Nat.choose_add_le_add_one_pow v (Module.finrank ℚ K))

theorem galois_local_factor (p v : ℕ) :
    LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v) =
      2 ^ galoisLocalExponent K p v * galoisLocalUnitNat K p v := by
  exact (Nat.ordProj_mul_ordCompl_eq_self
    (LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v)) 2).symm

theorem galois_local_factor_int (p v : ℕ) :
    (LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v) : ℤ) =
      (2 : ℤ) ^ galoisLocalExponent K p v * galoisLocalUnit K p v := by
  unfold galoisLocalUnit
  exact_mod_cast galois_local_factor K p v

theorem galois_local_unit_pos {p : ℕ} (hp : p.Prime) (v : ℕ) :
    0 < galoisLocalUnitNat K p v :=
  Nat.ordCompl_pos 2 (galois_local_positive K hp v).ne'

theorem galois_local_unit_coprime {p : ℕ} (hp : p.Prime) (v : ℕ) :
    Nat.Coprime (galoisLocalUnit K p v).natAbs 2 := by
  simpa only [galoisLocalUnit, galoisLocalUnitNat, Int.natAbs_natCast] using
    (Nat.coprime_ordCompl Nat.prime_two (galois_local_positive K hp v).ne').symm

theorem galois_local_unit_le {p : ℕ} (hp : p.Prime) (v : ℕ) :
    galoisLocalUnitNat K p v ≤ (v + 1) ^ Module.finrank ℚ K :=
  (Nat.ordCompl_le _ 2).trans (galois_local_polynomial K hp v)

@[simp] theorem galois_local_exponent_zero (p : ℕ) :
    galoisLocalExponent K p 0 = 0 := by
  simp [galoisLocalExponent]

@[simp] theorem galois_local_unit_zero (p : ℕ) :
    galoisLocalUnit K p 0 = 1 := by
  simp [galoisLocalUnit, galoisLocalUnitNat]

@[simp] theorem galois_local_unitNat_zero (p : ℕ) :
    galoisLocalUnitNat K p 0 = 1 := by
  simp [galoisLocalUnitNat]

theorem galois_exponent_le {s p v : ℕ}
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) (hp : p.Prime) :
    galoisLocalExponent K p v ≤ s * v := by
  apply Nat.factorization_le_of_le_pow
  have h := LambertDigits.Applications.Classical.idealDivisorCount_prime_pow_le_of_normEquivalences K
    (LambertDigits.Applications.Classical.actualIdealPrimeNormEquivalences K) hp v
  simpa only [hdegree, ← pow_mul] using h

theorem galois_degree_ge_three {s : ℕ} (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) :
    3 ≤ Module.finrank ℚ K := by
  have hp : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  norm_num at hp
  omega

theorem galois_exponent_parameter_le_degree {s : ℕ}
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) :
    s ≤ Module.finrank ℚ K := by
  have h := Nat.lt_two_pow_self (n := s)
  omega

theorem galois_active_density_pos : 0 < 1 / (Module.finrank ℚ K : ℝ) :=
  one_div_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))

theorem galois_active_density_lt_half (hdegree : 3 ≤ Module.finrank ℚ K) :
    1 / (Module.finrank ℚ K : ℝ) < (1 : ℝ) / 2 := by
  have hd : (3 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hdegree
  apply (div_lt_iff₀ (by linarith : (0 : ℝ) < Module.finrank ℚ K)).mpr
  linarith

theorem galois_active_density_ne_half {s : ℕ} (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) :
    1 / (Module.finrank ℚ K : ℝ) ≠ (1 : ℝ) / 2 :=
  (galois_active_density_lt_half K (galois_degree_ge_three K hs hdegree)).ne

theorem galois_support_density :
    LambertDigits.Resonance.ZeroBlocks.supportDensity (LambertDigits.Applications.Classical.idealDivisorCoefficients K) = 1 := by
  apply LambertDigits.Resonance.ZeroBlocks.supportDensity_eq_one_of_nonzero
  intro n hn
  change (LambertDigits.Applications.Classical.idealDivisorCount K n : ℤ) ≠ 0
  exact_mod_cast (LambertDigits.Applications.Classical.idealDivisorCount_pos K hn).ne'

variable [IsGalois ℚ K]

theorem galois_local_first {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ LambertDigits.Applications.Classical.idealRamifiedPrimes K) :
    LambertDigits.Applications.Classical.idealDivisorCount K p =
      if p ∈ LambertDigits.Applications.Classical.idealCompletelySplitPrimes K
      then Module.finrank ℚ K + 1 else 1 :=
  LambertDigits.Applications.Classical.idealDivisorCount_prime_dichotomy_of_normEquivalences K
    (LambertDigits.Applications.Classical.actualIdealPrimeNormEquivalences K) hp hnot

theorem galois_local_first_active {s p : ℕ}
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (hp : p ∈ LambertDigits.Applications.Classical.idealCompletelySplitPrimes K) :
    galoisLocalExponent K p 1 = s ∧ galoisLocalUnit K p 1 = 1 := by
  have hg : LambertDigits.Applications.Classical.idealDivisorCount K p = 2 ^ s := by
    simpa only [if_pos hp, hdegree] using galois_local_first K hp.1 hp.2.1
  constructor
  · simp only [galoisLocalExponent, pow_one, hg]
    exact Nat.factorization_pow_self Nat.prime_two
  · simp only [galoisLocalUnit, galoisLocalUnitNat, pow_one, hg,
      Nat.ordCompl_self_pow Nat.prime_two, Nat.cast_one]

theorem galois_local_first_inactive {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ LambertDigits.Applications.Classical.idealRamifiedPrimes K)
    (hinactive : p ∉ LambertDigits.Applications.Classical.idealCompletelySplitPrimes K) :
    galoisLocalExponent K p 1 = 0 ∧ galoisLocalUnit K p 1 = 1 := by
  have hg : LambertDigits.Applications.Classical.idealDivisorCount K p = 1 := by
    simpa only [if_neg hinactive] using galois_local_first K hp hnot
  simp [galoisLocalExponent, galoisLocalUnit, galoisLocalUnitNat, hg]

/-- The required Mertens law holds for every Galois extension. -/
theorem galois_active_mertens :
    LambertDigits.Resonance.ZeroBlocks.ActiveMertens (LambertDigits.Applications.Classical.idealCompletelySplitPrimes K)
      (1 / (Module.finrank ℚ K : ℝ)) :=
  LambertDigits.Applications.Classical.idealCompletelySplitPrimes_activeMertens K

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.galois_local_factor_int
#print axioms LambertDigits.NumberFields.Galois.galois_local_polynomial
#print axioms LambertDigits.NumberFields.Galois.galois_exponent_le
#print axioms LambertDigits.NumberFields.Galois.galois_active_mertens
#print axioms LambertDigits.NumberFields.Galois.galois_active_density_ne_half
#print axioms LambertDigits.NumberFields.Galois.galois_support_density
