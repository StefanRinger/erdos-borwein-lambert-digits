import LambertDigits.Pairs.FixedGap.Definitions
import LambertDigits.Digits.Laws.MarksDensitiesExistence

/-! # The literal pure local data of the divisor function -/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Pairs.FixedGap

/-- Paper: cor:single-gap (Corollary 4.7), the exact pure factors
of τ: the local exponent is v₂(v+1), the local mark is its odd part. -/
def tauFactors : LambertDigits.Resonance.Natural.PureLocalFactors 2 1 where
  two_le_c := by decide
  one_le_t := by decide
  S₀ := ∅
  S₀_prime := by simp
  G := fun _ v => (v+1 : ℕ)
  H := fun _ _ => 1
  G_zero := by simp
  G_one := by simp
  H_zero := by simp
  e := fun _ v => (v+1).factorization 2
  u := fun _ v => (ordCompl[2] (v+1) : ℕ)
  factor := by
    intro p hp v
    simp only [notMem_empty, ↓reduceIte]
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self (v+1) 2).symm
  zero := by
    intro p hp v hv
    simp at hv
    omega
  unit := by
    intro p hp v hv
    simpa only [Int.natAbs_natCast] using
      (Nat.coprime_ordCompl Nat.prime_two (by omega : v+1 ≠ 0)).symm
  ordinary_zero := by simp
  ordinary_one := by
    intro p hp h
    norm_num [Nat.prime_two.factorization_self]
  C := 1
  one_le_C := le_rfl
  exponent_ordinary := by
    intro p hp hs v
    simp only [one_mul]
    exact_mod_cast (Nat.lt_succ_iff.mp (Nat.factorization_lt 2 (by omega : v+1 ≠ 0)))
  exponent_exceptional := by simp
  unit_growth := by
    intro p hp v
    simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (ordCompl[2] (v+1))), Real.rpow_one, one_mul]
    have h := Nat.ordCompl_le (v+1) 2
    exact_mod_cast (show ordCompl[2] (v+1) ≤ 1+v by omega)

/-- Paper: cor:single-gap (Corollary 4.7), the pure divisor mark
is literally the existing odd part Uτ(n), for every positive source. -/
theorem tauUnitMark {n : ℕ} (hn : n ≠ 0) :
    unitMark tauFactors n = (LambertDigits.Digits.Laws.markU n : ℤ) := by
  simp only [unitMark, LambertDigits.Binary.PureLocalData.unitMark,
    LambertDigits.Resonance.Natural.PureLocalFactors.toPureLocalData,
    LambertDigits.Resonance.Natural.PureLocalFactors.toGeneralLocalData, tauFactors,
    prod_empty, sdiff_empty, one_mul]
  rw [LambertDigits.Digits.Laws.markU_eq_primeFactors_prod hn, Nat.cast_prod, ← Nat.support_factorization]

/-- Paper: cor:single-gap (Corollary 4.7), the pure divisor exponent
is literally v₂(τ(n)), for every positive source. -/
theorem tauExponent {n : ℕ} (hn : n ≠ 0) :
    exponent tauFactors n = LambertDigits.Digits.Laws.vTau n := by
  simp only [exponent, LambertDigits.Binary.PureLocalData.exponent,
    LambertDigits.Resonance.Natural.PureLocalFactors.toPureLocalData,
    LambertDigits.Resonance.Natural.PureLocalFactors.toGeneralLocalData, tauFactors,
    sum_empty, sdiff_empty, zero_add]
  rw [LambertDigits.Digits.Laws.vTau, ← Nat.factorization_def _ Nat.prime_two,
    LambertDigits.Digits.Foundation.BinaryObstruction.tau, Nat.card_divisors hn, Nat.factorization_prod_apply (by simp),
    ← Nat.support_factorization]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.tauUnitMark
#print axioms LambertDigits.Pairs.FixedGap.tauExponent
