import LambertDigits.Pairs.FixedGap.TauData

/-! # Exact divisor-value events and their odd-part constants -/

noncomputable section
open Filter Finset
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: cor:single-gap (Corollary 4.7), the literal marked
ratio a/a′, independent of the binary exponent in r. -/
def tauOddRatioSet (a a' : ℕ) : Set (ℤ × ℤ) :=
  {z | (a' : ℤ)*z.2 = (a : ℤ)*z.1}

/-- Paper: cor:single-gap (Corollary 4.7), the actual τ phase
is exactly the odd-part relation; its t=1 congruence imposes no extra event. -/
theorem tauPhaseEvent {n : ℕ} (hn : n ≠ 0) (a a' : ℕ) (m : ℤ) :
    phaseEvent tauFactors 1 m (tauOddRatioSet a a') n ↔
      a'*LambertDigits.Digits.Laws.markU (n+1)=a*LambertDigits.Digits.Laws.markU n := by
  have hn1 : n+1 ≠ 0 := by omega
  simp only [phaseEvent, markPair, tauUnitMark hn, tauUnitMark hn1,
    tauOddRatioSet, Set.mem_setOf_eq, Nat.cast_one, one_dvd, and_true,
    ← Nat.cast_mul, Int.natCast_inj]

/-- Paper: cor:single-gap (Corollary 4.7), equality of two divisor
values is equivalent to equality of their exact odd parts and valuations. -/
theorem tauValueEquality (n N : ℕ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.tau N = LambertDigits.Digits.Foundation.BinaryObstruction.tau n ↔
      LambertDigits.Digits.Laws.markU N=LambertDigits.Digits.Laws.markU n ∧ LambertDigits.Digits.Laws.vTau N=LambertDigits.Digits.Laws.vTau n := by
  constructor
  · intro h
    constructor
    · simp only [LambertDigits.Digits.Laws.markU, LambertDigits.Digits.Laws.vTau, h]
    · simp only [LambertDigits.Digits.Laws.vTau, h]
  · rintro ⟨hu, he⟩
    rw [LambertDigits.Digits.Laws.tau_eq_markU_mul_pow N, LambertDigits.Digits.Laws.tau_eq_markU_mul_pow n, hu, he]

/-- Paper: cor:single-gap (Corollary 4.7), the actual τ equality
is literally the m=0 marked event, on every positive source. -/
theorem tauEqualityExactEvent {n : ℕ} (hn : n ≠ 0) :
    exactEvent tauFactors 1 0 (tauOddRatioSet 1 1) n ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.tau n=LambertDigits.Digits.Foundation.BinaryObstruction.tau (n+1) := by
  have hn1 : n+1 ≠ 0 := by omega
  simp only [exactEvent, markPair, tauUnitMark hn, tauUnitMark hn1,
    tauOddRatioSet, Set.mem_setOf_eq, Nat.cast_one, one_mul, Int.natCast_inj,
    exponentDifference, tauExponent hn, tauExponent hn1, sub_eq_zero]
  rw [← tauValueEquality]
  exact eq_comm

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.tauPhaseEvent
#print axioms LambertDigits.Pairs.FixedGap.tauEqualityExactEvent
