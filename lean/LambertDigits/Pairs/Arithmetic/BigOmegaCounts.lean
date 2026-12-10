import LambertDigits.Pairs.Arithmetic.TameMinusCounts
import LambertDigits.Pairs.Arithmetic.UnmarkedCounts
import LambertDigits.Additive.Model.TameSourceWidth

/-! # Literal multiplicity-counting Omega counters and source adapters -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The multiplicity-counting function satisfies the actual additive class. -/
theorem bigOmegaClass : LambertDigits.Additive.Model.Class ArithmeticFunction.cardFactors := by
  refine ⟨?_,fun p hp => ArithmeticFunction.cardFactors_apply_prime hp⟩
  intro m n hm hn hcop
  exact ArithmeticFunction.cardFactors_mul hm hn

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
Its exact prime-power value supplies the tame bound with constant one. -/
theorem bigOmegaPrimePowerBound (p v : ℕ) (hp : p.Prime) (hv : 1 ≤ v) :
    ArithmeticFunction.cardFactors (p^v) ≤ 1*v := by
  simp [ArithmeticFunction.cardFactors_apply_prime_pow hp]

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The multiplicity-counting example is tame with its actual constant. -/
theorem bigOmegaTame : LambertDigits.Additive.Model.tame ArithmeticFunction.cardFactors :=
  ⟨1,le_rfl,bigOmegaPrimePowerBound⟩

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
Every actual Omega-minus fiber has the concrete finite source cutoff 2m. -/
theorem bigOmegaTwoMulLE (n : ℕ) : 2*ArithmeticFunction.cardFactors n ≤ n := by
  by_cases hn : n = 0
  · simp [hn]
  · exact (Nat.mul_le_pow (by decide : 2 ≠ 1) (ArithmeticFunction.cardFactors n)).trans
      (LambertDigits.Additive.Model.two_pow_cardFactors_le hn)

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
Natural subtraction agrees exactly with the genuine integer Omega height. -/
theorem bigOmegaMinusCast (n : ℕ) :
    ((n-ArithmeticFunction.cardFactors n : ℕ) : ℤ) =
      additiveMinusHeight ArithmeticFunction.cardFactors n := by
  have hn := bigOmegaTwoMulLE n
  exact Int.ofNat_sub (by omega : ArithmeticFunction.cardFactors n ≤ n)

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The literal positive-source preimage count for n plus Omega(n). -/
def bigOmegaPlusCount (m : ℕ) : ℕ :=
  ((Icc 1 m).filter fun n => n+ArithmeticFunction.cardFactors n = m).card

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The literal positive-source preimage count for n minus Omega(n). -/
def bigOmegaMinusCount (m : ℕ) : ℕ :=
  ((Icc 1 (2*m)).filter fun n => n-ArithmeticFunction.cardFactors n = m).card

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The actual plus counter is the existing tame-plus source statistic. -/
theorem bigOmegaPlusCountEq :
    bigOmegaPlusCount = LambertDigits.Additive.Model.H ArithmeticFunction.cardFactors := rfl

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The explicit multiplicity minus pair counter equals the integer-height
counter of the genuine tame construction. -/
theorem bigOmegaMinusPairsEq (X : ℝ) :
    bigOmegaMinusPairs X = additiveMinusPairs ArithmeticFunction.cardFactors X := by
  apply congrArg Finset.card
  apply filter_congr
  intro p hp
  rw [← bigOmegaMinusCast,← bigOmegaMinusCast]
  exact and_congr_right (fun _ => Int.natCast_inj.symm)

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The finite Omega-minus counter omits no positive source of any height. -/
theorem bigOmegaMinusCountZeroIff (m : ℕ) :
    bigOmegaMinusCount m = 0 ↔
      ∀ n : ℕ, 1 ≤ n → additiveMinusHeight ArithmeticFunction.cardFactors n ≠ (m : ℤ) := by
  simp only [bigOmegaMinusCount,card_eq_zero,filter_eq_empty_iff,mem_Icc]
  constructor
  · intro h n hn heq
    have heqN : n-ArithmeticFunction.cardFactors n = m := by
      apply Int.ofNat_inj.mp
      simpa only [bigOmegaMinusCast] using heq
    have hbound := bigOmegaTwoMulLE n
    exact h ⟨hn,by omega⟩ heqN
  · intro h n hn heq
    apply h n hn.1
    rw [← bigOmegaMinusCast,heq]

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.bigOmegaClass
#print axioms LambertDigits.Pairs.Arithmetic.bigOmegaMinusPairsEq
#print axioms LambertDigits.Pairs.Arithmetic.bigOmegaMinusCountZeroIff
