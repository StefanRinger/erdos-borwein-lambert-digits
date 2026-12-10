import LambertDigits.Pairs.FixedGap.TauRatioLimit
import LambertDigits.Pairs.FixedGap.TauPositive

/-! # The complete positive-constant divisor specializations -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the actual equality
constant cτ is the odd-ratio constant at one. -/
def tauEqualityConstant : ℝ := tauRatioConstant 1 1

/-- Paper: cor:single-gap (Corollary 4.7), cτ,1=cτ literally. -/
theorem tauRatioConstantOne : tauRatioConstant 1 1=tauEqualityConstant := rfl

/-- Paper: cor:single-gap (Corollary 4.7), the complete τ equality
asymptotic with its strictly positive literal natural-density constant. -/
theorem tauEqualityLaw (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    0 < tauEqualityConstant ∧
      Tendsto (fun x : ℝ => (2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
        (((Ioc 0 ⌊x⌋₊).filter
          (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.tau n=LambertDigits.Digits.Foundation.BinaryObstruction.tau (n+1))).card : ℝ))
        atTop (𝓝 tauEqualityConstant) :=
  ⟨tauEqualityConstantPositive, tauEqualityPrefixLimit hAS⟩

/-- Paper: cor:single-gap (Corollary 4.7), the complete rational
τ-ratio asymptotic for r=2^m a/a′. Its positive literal density is
independent of m and depends only on the stated odd ratio a/a′. -/
theorem tauRatioLaw (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {a a' : ℕ}
    (ha : Odd a) (ha' : Odd a') (_hcop : Nat.Coprime a a') (m : ℤ) :
    0 < tauRatioConstant a a' ∧
      Tendsto (fun x : ℝ => (2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
        (((Ioc 0 ⌊x⌋₊).filter (fun n =>
          (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n+1) : ℝ)=
            (2 : ℝ)^m*(a : ℝ)/(a' : ℝ)*(LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℝ))).card : ℝ))
        atTop (𝓝 (tauRatioConstant a a')) :=
  ⟨tauRatioConstantPositive ha ha', tauRatioPrefixLimit hAS ha ha' m⟩

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.tauEqualityLaw
#print axioms LambertDigits.Pairs.FixedGap.tauRatioLaw
