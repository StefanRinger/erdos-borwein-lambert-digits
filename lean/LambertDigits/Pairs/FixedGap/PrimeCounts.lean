import LambertDigits.Pairs.FixedGap.PrimeCountData
import LambertDigits.Pairs.FixedGap.UnmarkedRate
import LambertDigits.Pairs.FixedGap.Endpoints

/-! # The literal fixed-gap counts for ω and Ω -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Binary.PrimeFactorPowers

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the exact dyadic ω/Ω
counts have the stated relative error on every real scale. -/
theorem primeCountDyadicRate (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (multiplicity : Bool) (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      |(2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)/u)*
        (((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter
          (fun n => primeCount multiplicity n=primeCount multiplicity (n+b))).card : ℝ)-1| ≤
            C*relativeErrorRate u := by
  obtain ⟨C, hC, h⟩ := unmarkedDyadicRate (uniformProgressionLaw hAS)
    (primeCountFactors multiplicity) b hb 0
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with u hu
  have he : (fun n => exponentDifference (primeCountFactors multiplicity) b n = 0) =
      (fun n => primeCount multiplicity n=primeCount multiplicity (n+b)) := by
    funext n
    apply propext
    simp only [exponentDifference, primeCountExponent, sub_eq_zero, Int.natCast_inj]
    exact eq_comm
  unfold dyadicEventMass at hu
  rw [he] at hu
  convert! hu using 1 <;> simp only [div_mul_eq_mul_div, ← mul_div_assoc] <;> congr 6 <;> ext n <;> simp

/-- Paper: cor:single-gap (Corollary 4.7), the exact natural prefix
asymptotic for ω and Ω, with leading constant one, at every real scale. -/
theorem primeCountPrefixLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (multiplicity : Bool) (b : ℕ) (hb : 1 ≤ b) :
    Tendsto (fun x : ℝ => (2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
      (((Ioc 0 ⌊x⌋₊).filter
        (fun n => primeCount multiplicity n=primeCount multiplicity (n+b))).card : ℝ))
      atTop (𝓝 1) := by
  obtain ⟨κ, hκ, h⟩ := singleGapOnEveryRealScale hAS (primeCountFactors multiplicity) b hb 0 Set.univ
  have heq : κ=1 := tendsto_nhds_unique hκ (primeCountPhaseDensity multiplicity b 0)
  subst κ
  have he : exactEvent (primeCountFactors multiplicity) b 0 Set.univ =
      (fun n => primeCount multiplicity n=primeCount multiplicity (n+b)) := by
    funext n
    exact propext (primeCountExactEvent multiplicity b n)
  apply h.congr
  intro x
  unfold normalizedPrefixCount exactPrefixCount
  rw [he]
  congr 3
  ext n
  simp

/-- Paper: cor:single-gap (Corollary 4.7), the literal ω equality
has leading constant one at every real endpoint. -/
theorem omegaEqualPrefixLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (b : ℕ) (hb : 1 ≤ b) :
    Tendsto (fun x : ℝ => (2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
      (((Ioc 0 ⌊x⌋₊).filter (fun n => LambertDigits.Digits.Laws.omega n=LambertDigits.Digits.Laws.omega (n+b))).card : ℝ))
      atTop (𝓝 1) := by
  simpa only [primeCount, Bool.false_eq_true, ↓reduceIte] using primeCountPrefixLimit hAS false b hb

/-- Paper: cor:single-gap (Corollary 4.7), the literal Ω equality
has leading constant one at every real endpoint. -/
theorem bigOmegaEqualPrefixLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (b : ℕ) (hb : 1 ≤ b) :
    Tendsto (fun x : ℝ => (2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
      (((Ioc 0 ⌊x⌋₊).filter
        (fun n => ArithmeticFunction.cardFactors n=ArithmeticFunction.cardFactors (n+b))).card : ℝ))
      atTop (𝓝 1) := by
  simpa only [primeCount, ↓reduceIte] using primeCountPrefixLimit hAS true b hb

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.primeCountDyadicRate
#print axioms LambertDigits.Pairs.FixedGap.primeCountPrefixLimit
#print axioms LambertDigits.Pairs.FixedGap.omegaEqualPrefixLimit
#print axioms LambertDigits.Pairs.FixedGap.bigOmegaEqualPrefixLimit
