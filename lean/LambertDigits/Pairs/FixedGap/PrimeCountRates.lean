import LambertDigits.Pairs.FixedGap.PrimeCounts
import LambertDigits.Pairs.FixedGap.DyadicPrefixQuantitative

/-! # The stated relative error for ω and Ω on every real prefix -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Binary.PrimeFactorPowers

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the exact prime-count
prefix relative error is O((log log log x)²(log log x)⁻¹/⁴). -/
theorem primeCountPrefixRate (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (multiplicity : Bool) (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
        (((Ioc 0 ⌊x⌋₊).filter
          (fun n => primeCount multiplicity n=primeCount multiplicity (n+b))).card : ℝ)-1| ≤
            C*relativeErrorRate x := by
  obtain ⟨C, hC, h⟩ := dyadicPrefixErrorBound
    (fun n => primeCount multiplicity n=primeCount multiplicity (n+b)) 1 (by
      obtain ⟨D, hD, hd⟩ := primeCountDyadicRate hAS multiplicity b hb
      refine ⟨D, hD, ?_⟩
      filter_upwards [hd] with u hu
      convert! hu using 1 <;> congr 6 <;> ext n <;> simp)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with x hx
  convert! hx using 1 <;> congr 6 <;> ext n <;> simp

/-- Paper: cor:single-gap (Corollary 4.7), the literal ω equality
has the stated explicit relative error at every real endpoint. -/
theorem omegaEqualPrefixRate (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
        (((Ioc 0 ⌊x⌋₊).filter (fun n => LambertDigits.Digits.Laws.omega n=LambertDigits.Digits.Laws.omega (n+b))).card : ℝ)-1| ≤
          C*relativeErrorRate x := by
  simpa only [primeCount, Bool.false_eq_true, ↓reduceIte] using primeCountPrefixRate hAS false b hb

/-- Paper: cor:single-gap (Corollary 4.7), the literal Ω equality
has the stated explicit relative error at every real endpoint. -/
theorem bigOmegaEqualPrefixRate (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
        (((Ioc 0 ⌊x⌋₊).filter
          (fun n => ArithmeticFunction.cardFactors n=ArithmeticFunction.cardFactors (n+b))).card : ℝ)-1| ≤
            C*relativeErrorRate x := by
  simpa only [primeCount, ↓reduceIte] using primeCountPrefixRate hAS true b hb

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.primeCountPrefixRate
#print axioms LambertDigits.Pairs.FixedGap.omegaEqualPrefixRate
#print axioms LambertDigits.Pairs.FixedGap.bigOmegaEqualPrefixRate
