import LambertDigits.Resonance.ZeroBlocks.SupportDensityArithmetic
import LambertDigits.NumberFields.Galois.Foundations

/-! # The literal capped small-prime record

The existing divisibility counter uses k+1 to retain powers 1 through k.
The periodic modulus remains exactly p^k. Both the exponent and the mark
are reset on the printed total-valuation overflow event.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Resonance.ZeroBlocks

/-- Paper: eq:res-capped-decomposition (Equation C.10), the residue
record with cap k is periodic modulo p^k, including the zero residue. -/
theorem cappedValuationExactPeriod {p k Q m n : ℕ}
    (hQ : p ^ k ∣ Q) (hmod : Nat.ModEq Q m n) :
    cappedValuation p (k + 1) m = cappedValuation p (k + 1) n := by
  unfold cappedValuation
  congr 1
  apply filter_congr
  intro v hv
  have hvk : v ≤ k := by simpa using (mem_Icc.mp hv).2
  exact hmod.dvd_iff ((pow_dvd_pow p hvk).trans hQ)

/-- Paper: eq:res-capped-decomposition (Equation C.10), the cap is
inactive on the printed event excluding divisibility by p^k. -/
theorem cappedValuationExactOfUnsaturated {p k n : ℕ}
    (hp : p.Prime) (hn : n ≠ 0) (hunsat : ¬ p ^ k ∣ n) :
    cappedValuation p (k + 1) n = n.factorization p := by
  apply cappedValuation_eq_factorization hp hn (by omega)
  intro hdiv
  exact hunsat ((pow_dvd_pow p (Nat.le_succ k)).trans hdiv)

/-- Paper: eq:res-capped-decomposition (Equation C.10), exactly the
product Q of the printed variable prime powers. -/
def smallPrimeRecordModulus (P : ℕ) (k : ℕ → ℕ) : ℕ :=
  ∏ p ∈ P.primesLE, p ^ k p

/-- Paper: eq:res-capped-decomposition (Equation C.10), total capped
small valuation count; its threshold is w, not the exponent bound. -/
def cappedSmallValuationCount (P : ℕ) (k : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ P.primesLE, cappedValuation p (k p + 1) m

/-- Paper: eq:res-capped-decomposition (Equation C.10), the raw
small-prime exponent and mark retain every local valuation-zero factor. -/
def rawCappedSmallRecord {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (P : ℕ) (k : ℕ → ℕ) (m : ℕ) : ℕ × ℤ :=
  (∑ p ∈ P.primesLE, d.e p (cappedValuation p (k p + 1) m),
   ∏ p ∈ P.primesLE, d.u p (cappedValuation p (k p + 1) m))

/-- Paper: eq:res-capped-decomposition (Equation C.10), both recorded
values are reset to zero exactly when the capped valuation sum exceeds w. -/
def cappedSmallRecord {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (P : ℕ) (k : ℕ → ℕ) (w m : ℕ) : ℕ × ℤ :=
  if cappedSmallValuationCount P k m ≤ w then rawCappedSmallRecord d P k m
  else (0, 0)

/-- Paper: eq:res-capped-decomposition (Equation C.10), the unchanged
small-factor record before capping, used only at a positive integer. -/
def rawSmallRecord {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (P m : ℕ) : ℕ × ℤ :=
  (∑ p ∈ P.primesLE, d.e p (m.factorization p),
   ∏ p ∈ P.primesLE, d.u p (m.factorization p))

/-- Paper: eq:res-capped-decomposition (Equation C.10), every included
prime cap is determined by the literal modulus Q. -/
theorem cappedSmallValuationCoordinateModEq {P m n : ℕ} {k : ℕ → ℕ}
    (hmod : Nat.ModEq (smallPrimeRecordModulus P k) m n)
    {p : ℕ} (hp : p ∈ P.primesLE) :
    cappedValuation p (k p + 1) m = cappedValuation p (k p + 1) n := by
  apply cappedValuationExactPeriod _ hmod
  exact dvd_prod_of_mem (fun p => p ^ k p) hp

/-- Paper: eq:res-capped-decomposition (Equation C.10), the cap-selection
threshold is determined by the same Q-residue. -/
theorem cappedSmallValuationCountModEq {P m n : ℕ} {k : ℕ → ℕ}
    (hmod : Nat.ModEq (smallPrimeRecordModulus P k) m n) :
    cappedSmallValuationCount P k m = cappedSmallValuationCount P k n := by
  apply sum_congr rfl
  intro p hp
  exact cappedSmallValuationCoordinateModEq hmod hp

/-- Paper: eq:res-capped-decomposition (Equation C.10), exact joint
periodicity of the raw exponent and mark under the printed modulus. -/
theorem rawCappedSmallRecordModEq {c t P m n : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) {k : ℕ → ℕ}
    (hmod : Nat.ModEq (smallPrimeRecordModulus P k) m n) :
    rawCappedSmallRecord d P k m = rawCappedSmallRecord d P k n := by
  dsimp only [rawCappedSmallRecord, rawSmallRecord]
  apply Prod.ext <;> dsimp only
  · apply sum_congr rfl
    intro p hp
    rw [cappedSmallValuationCoordinateModEq hmod hp]
  · apply prod_congr rfl
    intro p hp
    rw [cappedSmallValuationCoordinateModEq hmod hp]

/-- Paper: eq:res-capped-decomposition (Equation C.10), exact joint
periodicity remains true after the simultaneous overflow reset. -/
theorem cappedSmallRecordModEq {c t P m n : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) {k : ℕ → ℕ} (w : ℕ)
    (hmod : Nat.ModEq (smallPrimeRecordModulus P k) m n) :
    cappedSmallRecord d P k w m = cappedSmallRecord d P k w n := by
  unfold cappedSmallRecord
  rw [cappedSmallValuationCountModEq hmod, rawCappedSmallRecordModEq d hmod]

/-- Paper: eq:res-capped-decomposition (Equation C.10), on the printed
unsaturated event the raw cap record equals the actual small-factor record. -/
theorem rawCappedSmallRecordEqOfUnsaturated {c t P m : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) {k : ℕ → ℕ} (hm : m ≠ 0)
    (hunsat : ∀ p ∈ P.primesLE, ¬ p ^ k p ∣ m) :
    rawCappedSmallRecord d P k m = rawSmallRecord d P m := by
  have heq (p : ℕ) (hp : p ∈ P.primesLE) :
      cappedValuation p (k p + 1) m = m.factorization p :=
    cappedValuationExactOfUnsaturated (Nat.prime_of_mem_primesLE hp) hm (hunsat p hp)
  dsimp only [rawCappedSmallRecord, rawSmallRecord]
  apply Prod.ext <;> dsimp only
  · apply sum_congr rfl
    intro p hp
    rw [heq p hp]
  · apply prod_congr rfl
    intro p hp
    rw [heq p hp]

/-- Paper: eq:res-capped-decomposition (Equation C.10), exact agreement
of both recorded components when the true small valuation sum is at most w. -/
theorem cappedSmallRecordEqOfGood {c t P m : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) {k : ℕ → ℕ} (w : ℕ)
    (hm : m ≠ 0) (hunsat : ∀ p ∈ P.primesLE, ¬ p ^ k p ∣ m)
    (hcount : (∑ p ∈ P.primesLE, m.factorization p) ≤ w) :
    cappedSmallRecord d P k w m = rawSmallRecord d P m := by
  have hcount' : cappedSmallValuationCount P k m ≤ w := by
    convert hcount using 1
    apply sum_congr rfl
    intro p hp
    exact cappedValuationExactOfUnsaturated
      (Nat.prime_of_mem_primesLE hp) hm (hunsat p hp)
  rw [cappedSmallRecord, if_pos hcount']
  exact rawCappedSmallRecordEqOfUnsaturated d hm hunsat

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.cappedValuationExactPeriod
#print axioms LambertDigits.Foundations.Analytic.cappedValuationExactOfUnsaturated
#print axioms LambertDigits.Foundations.Analytic.cappedSmallValuationCoordinateModEq
#print axioms LambertDigits.Foundations.Analytic.cappedSmallValuationCountModEq
#print axioms LambertDigits.Foundations.Analytic.rawCappedSmallRecordModEq
#print axioms LambertDigits.Foundations.Analytic.cappedSmallRecordModEq
#print axioms LambertDigits.Foundations.Analytic.rawCappedSmallRecordEqOfUnsaturated
#print axioms LambertDigits.Foundations.Analytic.cappedSmallRecordEqOfGood
