import LambertDigits.NumberFields.Galois.GaloisLocal

/-! # The actual local ideal factors for an arbitrary prime resonance base

The binary local adapter is generalized without changing its ideal counts,
ramified primes, active split primes, or growth constants. Only the chosen
prime valuation and its prime-free complementary factor are generalized.
-/

noncomputable section
open Finset Filter
open scoped NumberField BigOperators Topology Classical
universe u
namespace LambertDigits.Partial

variable (K : Type u) [Field K] [NumberField K]

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the actual
chosen-prime valuation of the local ideal divisor coefficient.
-/
def galoisPrimeLocalExponent (c p v : ℕ) : ℕ :=
  (LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v)).factorization c

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the actual
chosen-prime-free positive part of the local ideal divisor coefficient.
-/
def galoisPrimeLocalUnitNat (c p v : ℕ) : ℕ :=
  ordCompl[c] (LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v))

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the unchanged
actual local unit embedded in the signed local-data interface.
-/
def galoisPrimeLocalUnit (c p v : ℕ) : ℤ :=
  (galoisPrimeLocalUnitNat K c p v : ℤ)

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the exact
prime-part decomposition of every actual local ideal factor.
-/
theorem galoisPrimeLocalFactor (c p v : ℕ) :
    LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v) =
      c ^ galoisPrimeLocalExponent K c p v * galoisPrimeLocalUnitNat K c p v :=
  (Nat.ordProj_mul_ordCompl_eq_self (LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v)) c).symm

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the exact
local factorization in the signed integer interface.
-/
theorem galoisPrimeLocalFactorInt (c p v : ℕ) :
    (LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v) : ℤ) =
      (c : ℤ) ^ galoisPrimeLocalExponent K c p v * galoisPrimeLocalUnit K c p v := by
  unfold galoisPrimeLocalUnit
  exact_mod_cast galoisPrimeLocalFactor K c p v

/-- Paper: cor:galois-ternary (Corollary G.6) and
cor:galois-pure-resonance (Corollary G.7), genuine local purity for
every prime base, including all ramified prime factors.
-/
theorem galoisPrimeLocalUnitCoprime {c p : ℕ} (hc : c.Prime) (hp : p.Prime) (v : ℕ) :
    Nat.Coprime (galoisPrimeLocalUnit K c p v).natAbs c := by
  simpa only [galoisPrimeLocalUnit, galoisPrimeLocalUnitNat, Int.natAbs_natCast] using
    (Nat.coprime_ordCompl hc (LambertDigits.NumberFields.Galois.galois_local_positive K hp v).ne').symm

/-- Paper: cor:galois-pure-resonance (Corollary G.7), removing
the prime part preserves the existing polynomial local growth bound.
-/
theorem galoisPrimeLocalUnitLe (c : ℕ) {p : ℕ} (hp : p.Prime) (v : ℕ) :
    galoisPrimeLocalUnitNat K c p v ≤ (v + 1) ^ Module.finrank ℚ K :=
  (Nat.ordCompl_le _ c).trans (LambertDigits.NumberFields.Galois.galois_local_polynomial K hp v)

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the local
zeroth exponent is zero at every prime, including the exceptional set.
-/
@[simp] theorem galoisPrimeLocalExponentZero (c p : ℕ) :
    galoisPrimeLocalExponent K c p 0 = 0 := by
  simp [galoisPrimeLocalExponent]

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the local
zeroth unit is one at every prime, including the exceptional set.
-/
@[simp] theorem galoisPrimeLocalUnitZero (c p : ℕ) :
    galoisPrimeLocalUnit K c p 0 = 1 := by
  simp [galoisPrimeLocalUnit, galoisPrimeLocalUnitNat]

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the actual
local valuation has the same linear exponent bound for every prime base.
-/
theorem galoisPrimeExponentLe {c t p v : ℕ}
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) (hp : p.Prime) :
    galoisPrimeLocalExponent K c p v ≤ t * v := by
  apply Nat.factorization_le_of_le_pow
  have h := LambertDigits.Applications.Classical.idealDivisorCount_prime_pow_le_of_normEquivalences K
    (LambertDigits.Applications.Classical.actualIdealPrimeNormEquivalences K) hp v
  simpa only [hdegree, ← pow_mul] using h

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the degree
still bounds the resonance exponent, so no larger growth parameter is needed.
-/
theorem galoisPrimeExponentParameterLeDegree {c t : ℕ} (hc : c.Prime)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) : t ≤ Module.finrank ℚ K := by
  have hlt : t < 2 ^ t := Nat.lt_two_pow_self
  have hpow : 2 ^ t ≤ c ^ t := Nat.pow_le_pow_left hc.two_le t
  omega

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the signed
actual unit growth has the unchanged field-degree constant.
-/
theorem galoisPrimeUnitGrowth (c : ℕ) {p : ℕ} (hp : p.Prime) (v : ℕ) :
    |(galoisPrimeLocalUnit K c p v : ℝ)| ≤
      (Module.finrank ℚ K : ℝ) * (1 + (v : ℝ)) ^ (Module.finrank ℚ K : ℝ) := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hpow : (0 : ℝ) ≤ (1 + (v : ℝ)) ^ Module.finrank ℚ K := by positivity
  have hbound : (galoisPrimeLocalUnitNat K c p v : ℝ) ≤
      (1 + (v : ℝ)) ^ Module.finrank ℚ K := by
    have h := galoisPrimeLocalUnitLe K c hp v
    exact_mod_cast (by simpa only [Nat.add_comm v 1] using h)
  rw [Real.rpow_natCast]
  simpa only [galoisPrimeLocalUnit, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg (galoisPrimeLocalUnitNat K c p v) :
      (0 : ℝ) ≤ (galoisPrimeLocalUnitNat K c p v : ℝ))] using
    hbound.trans (le_mul_of_one_le_left hpow hd)

variable [IsGalois ℚ K]

/-- Paper: cor:galois-ternary (Corollary G.6) and
cor:galois-pure-resonance (Corollary G.7), the active first local
coefficient is the prescribed prime power with unit one.
-/
theorem galoisPrimeLocalFirstActive {c t p : ℕ} (hc : c.Prime)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hp : p ∈ LambertDigits.Applications.Classical.idealCompletelySplitPrimes K) :
    galoisPrimeLocalExponent K c p 1 = t ∧ galoisPrimeLocalUnit K c p 1 = 1 := by
  have hg : LambertDigits.Applications.Classical.idealDivisorCount K p = c ^ t := by
    simpa only [if_pos hp, hdegree] using LambertDigits.NumberFields.Galois.galois_local_first K hp.1 hp.2.1
  constructor
  · simp only [galoisPrimeLocalExponent, pow_one, hg]
    exact Nat.factorization_pow_self hc
  · simp only [galoisPrimeLocalUnit, galoisPrimeLocalUnitNat, pow_one, hg,
      Nat.ordCompl_self_pow hc, Nat.cast_one]

/-- Paper: cor:galois-ternary (Corollary G.6) and
cor:galois-pure-resonance (Corollary G.7), every actual unramified
inactive first coefficient remains one.
-/
theorem galoisPrimeLocalFirstInactive (c : ℕ) {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ LambertDigits.Applications.Classical.idealRamifiedPrimes K)
    (hinactive : p ∉ LambertDigits.Applications.Classical.idealCompletelySplitPrimes K) :
    galoisPrimeLocalExponent K c p 1 = 0 ∧ galoisPrimeLocalUnit K c p 1 = 1 := by
  have hg : LambertDigits.Applications.Classical.idealDivisorCount K p = 1 := by
    simpa only [if_neg hinactive] using LambertDigits.NumberFields.Galois.galois_local_first K hp hnot
  simp [galoisPrimeLocalExponent, galoisPrimeLocalUnit, galoisPrimeLocalUnitNat, hg]

end LambertDigits.Partial
