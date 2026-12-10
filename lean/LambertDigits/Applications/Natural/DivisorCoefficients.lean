import LambertDigits.Resonance.Natural.Examples
import LambertDigits.Resonance.Natural.PhaseDiagram

/-! Paper: cor:EB (Corollary 9.1).

# The concrete coefficients in Corollary

The counting functions are the existing actual quantities `ω(n)` and
`Ω(n)`. Their product connection uses `sum_localCount` from LambertDigits.Binary.
For `τ(n²)`, the actual divisor count is connected through
`Nat.card_divisors` and the factorization of `n²`.
All local growth bounds are established here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Applications.Classical

open LambertDigits.Binary.PrimeFactorPowers

/-- Paper: cor:EB (Corollary 9.1). Natural local factors for the two literal prime-factor counting functions. -/
def primeCountMData (multiplicity : Bool) : LambertDigits.Resonance.ZeroBlocks.MData 2 where
  two_le_a := by decide
  G := fun v => 2 ^ localCount multiplicity v
  G_zero := by simp
  G_one := by simp
  K := 2
  two_le_K := le_rfl
  growth := by
    intro v
    push_cast
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (localCount_le multiplicity v)

/-- Paper: cor:EB (Corollary 9.1). The existing sum of local counts identifies the full coefficient product. -/
theorem primeCountMData_coeff (multiplicity : Bool) (n : ℕ) :
    (primeCountMData multiplicity).coeff n =
      (2 : ℤ) ^ primeCount multiplicity n := by
  simp only [LambertDigits.Resonance.ZeroBlocks.MData.coeff, primeCountMData, Nat.cast_pow, Nat.cast_ofNat]
  rw [prod_pow_eq_pow_sum, sum_localCount]

/-- Paper: cor:EB (Corollary 9.1). The actual sequence `2^ω(n)` belongs to `𝓜₂`. -/
theorem twoPowLittleOmega_isM :
    LambertDigits.Resonance.ZeroBlocks.IsM 2 (fun n => (2 : ℤ) ^ LambertDigits.Digits.Laws.omega n) := by
  refine ⟨primeCountMData false, fun n _hn => ?_⟩
  rw [primeCountMData_coeff]
  rfl

/-- Paper: cor:EB (Corollary 9.1). The actual sequence `2^Ω(n)` belongs to `𝓜₂`. -/
theorem twoPowBigOmega_isM :
    LambertDigits.Resonance.ZeroBlocks.IsM 2 (fun n => (2 : ℤ) ^ ArithmeticFunction.cardFactors n) := by
  refine ⟨primeCountMData true, fun n _hn => ?_⟩
  rw [primeCountMData_coeff]
  rfl

/-- Paper: cor:EB (Corollary 9.1). The precise local square-divisor factor has an exponential majorant. -/
theorem two_mul_add_one_le_three_pow (v : ℕ) : 2 * v + 1 ≤ 3 ^ v := by
  induction v with
  | zero => norm_num
  | succ v ih =>
      calc
        2 * (v + 1) + 1 ≤ 3 * (2 * v + 1) := by omega
        _ ≤ 3 * 3 ^ v := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (v + 1) := by rw [pow_succ]; ring

/-- Paper: cor:EB (Corollary 9.1). The local factors `2v+1` belong to the unextended class with prime value three. -/
def tauSquareMData : LambertDigits.Resonance.ZeroBlocks.MData 3 where
  two_le_a := by decide
  G := fun v => 2 * v + 1
  G_zero := rfl
  G_one := rfl
  K := 3
  two_le_K := by norm_num
  growth := by
    intro v
    exact_mod_cast two_mul_add_one_le_three_pow v

/-- Paper: cor:EB (Corollary 9.1). The coefficient is the literal number of divisors of `n²`, for positive `n`. -/
theorem tauSquareMData_coeff {n : ℕ} (hn : n ≠ 0) :
    tauSquareMData.coeff n = (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n ^ 2) : ℤ) := by
  rw [LambertDigits.Digits.Foundation.BinaryObstruction.tau, Nat.card_divisors (pow_ne_zero 2 hn),
    Nat.primeFactors_pow n (by decide : (2 : ℕ) ≠ 0), Nat.cast_prod]
  simp only [LambertDigits.Resonance.ZeroBlocks.MData.coeff, tauSquareMData, Nat.support_factorization]
  apply prod_congr rfl
  intro p _hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

/-- Paper: cor:EB (Corollary 9.1). The actual sequence `τ(n²)` belongs to `𝓜₃`; the unused value at zero is irrelevant. -/
theorem tauSquare_isM :
    LambertDigits.Resonance.ZeroBlocks.IsM 3 (fun n => (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n ^ 2) : ℤ)) := by
  refine ⟨tauSquareMData, fun n hn => ?_⟩
  exact (tauSquareMData_coeff (Nat.ne_of_gt hn)).symm

/-- Paper: cor:EB (Corollary 9.1). A prime is not a proper power, in the exact primitive-base API. -/
theorem prime_isPrimitiveBase {p : ℕ} (hp : p.Prime) : LambertDigits.Binary.IsPrimitiveBase p := by
  intro b s _hb hs heq
  have hsone : s = 1 := (hp.pow_eq_iff.mp heq.symm).2
  omega

/-- Paper: cor:EB (Corollary 9.1), reused local data or identity. -/
theorem two_isPrimitiveBase : LambertDigits.Binary.IsPrimitiveBase 2 :=
  prime_isPrimitiveBase Nat.prime_two

/-- Paper: cor:EB (Corollary 9.1), reused local data or identity. -/
theorem three_isPrimitiveBase : LambertDigits.Binary.IsPrimitiveBase 3 :=
  prime_isPrimitiveBase Nat.prime_three

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.primeCountMData_coeff
#print axioms LambertDigits.Applications.Classical.twoPowLittleOmega_isM
#print axioms LambertDigits.Applications.Classical.twoPowBigOmega_isM
#print axioms LambertDigits.Applications.Classical.two_mul_add_one_le_three_pow
#print axioms LambertDigits.Applications.Classical.tauSquareMData_coeff
#print axioms LambertDigits.Applications.Classical.tauSquare_isM
#print axioms LambertDigits.Applications.Classical.prime_isPrimitiveBase
#print axioms LambertDigits.Applications.Classical.two_isPrimitiveBase
#print axioms LambertDigits.Applications.Classical.three_isPrimitiveBase
