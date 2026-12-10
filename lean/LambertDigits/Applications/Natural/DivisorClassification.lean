import LambertDigits.Applications.Natural.FirstClass
import LambertDigits.Applications.Natural.DivisorCoefficients
import LambertDigits.Applications.Classical.OrderedFactorizations

/-! # The complete ordinary Lambert classification of Corollary
-/
noncomputable section
open scoped BigOperators
namespace LambertDigits.Applications.Natural
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Binary LambertDigits.Applications.Classical

/-- Paper: cor:EB (Corollary 9.1), prime coefficient values. -/
theorem ordinaryNormalIffNotPrimePower (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {p B : ℕ} (hp : p.Prime) (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : IsM p g) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = p ^ r := by
  have h := LambertDigits.Resonance.Natural.allActivePhaseDiagram_from_AS hAS
    (c := p) (t := 1) hp.two_le (by decide) (prime_isPrimitiveBase hp) hB
    (by simpa only [pow_one] using ordinaryIsAllActive hg)
  exact h

/-- Paper: cor:EB (Corollary 9.1), the literal Erdős–Borwein Lambert sum. -/
theorem erdosBorweinNormalIff (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  rw [← seriesValue_tau_eq_erdosBorwein hB]
  exact ordinaryNormalIffNotPrimePower hAS Nat.prime_two hB tauCoefficients_isM

/-- Paper: cor:EB (Corollary 9.1), the literal sequence 2^omega. -/
theorem twoPowOmegaNormalIff (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ+, (2 : ℝ) ^ LambertDigits.Digits.Laws.omega (n : ℕ) / (B : ℝ) ^ (n : ℕ)) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  simpa only [seriesValue, Int.cast_pow, Int.cast_ofNat] using
    ordinaryNormalIffNotPrimePower hAS Nat.prime_two hB twoPowLittleOmega_isM

/-- Paper: cor:EB (Corollary 9.1), the literal sequence 2^Omega. -/
theorem twoPowBigOmegaNormalIff (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ+, (2 : ℝ) ^ ArithmeticFunction.cardFactors (n : ℕ) /
        (B : ℝ) ^ (n : ℕ)) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  simpa only [seriesValue, Int.cast_pow, Int.cast_ofNat] using
    ordinaryNormalIffNotPrimePower hAS Nat.prime_two hB twoPowBigOmega_isM

/-- Paper: cor:EB (Corollary 9.1), all ordered divisor functions d_k, k ≥ 2. -/
theorem orderedDivisorsNormalIff (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (k : ℕ) (hk : 2 ≤ k) (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ+, (orderedDivisorCount k (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent k B := by
  rw [← seriesValue_orderedDivisorCoefficients k B]
  exact ordinaryNormalIffIndependent hAS hB (orderedDivisorCoefficients_isM hk)

/-- Paper: cor:EB (Corollary 9.1), the literal square-divisor sequence. -/
theorem tauSquareNormalIff (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ+, (LambertDigits.Digits.Foundation.BinaryObstruction.tau ((n : ℕ) ^ 2) : ℝ) / (B : ℝ) ^ (n : ℕ)) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 3 ^ r := by
  simpa only [seriesValue, Int.cast_natCast] using
    ordinaryNormalIffNotPrimePower hAS Nat.prime_three hB tauSquare_isM

/-- Paper: cor:EB (Corollary 9.1), all five classifications in one head. -/
theorem ordinaryLambertClassification (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (B : ℕ) (hB : 2 ≤ B) :
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) ∧
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ+, (2 : ℝ) ^ LambertDigits.Digits.Laws.omega (n : ℕ) / (B : ℝ) ^ (n : ℕ)) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) ∧
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ+, (2 : ℝ) ^ ArithmeticFunction.cardFactors (n : ℕ) /
        (B : ℝ) ^ (n : ℕ)) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) ∧
    (∀ k : ℕ, 2 ≤ k →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        (∑' n : ℕ+, (orderedDivisorCount k (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)) ↔
        LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent k B)) ∧
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ+, (LambertDigits.Digits.Foundation.BinaryObstruction.tau ((n : ℕ) ^ 2) : ℝ) / (B : ℝ) ^ (n : ℕ)) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 3 ^ r) :=
  ⟨erdosBorweinNormalIff hAS B hB, twoPowOmegaNormalIff hAS B hB,
    twoPowBigOmegaNormalIff hAS B hB,
    fun k hk => orderedDivisorsNormalIff hAS k hk B hB,
    tauSquareNormalIff hAS B hB⟩

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.ordinaryNormalIffNotPrimePower
#print axioms LambertDigits.Applications.Natural.erdosBorweinNormalIff
#print axioms LambertDigits.Applications.Natural.twoPowOmegaNormalIff
#print axioms LambertDigits.Applications.Natural.twoPowBigOmegaNormalIff
#print axioms LambertDigits.Applications.Natural.orderedDivisorsNormalIff
#print axioms LambertDigits.Applications.Natural.tauSquareNormalIff
#print axioms LambertDigits.Applications.Natural.ordinaryLambertClassification
