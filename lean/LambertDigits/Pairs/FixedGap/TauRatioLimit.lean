import LambertDigits.Pairs.FixedGap.TauRealRatio
import LambertDigits.Pairs.FixedGap.TauConstants

/-! # The literal rational-ratio asymptotic for divisor values -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the prefix asymptotic
for every r=2^m a/a′ with odd a,a′. The density constant depends only
on a/a′ and is the literal natural odd-part density. -/
theorem tauRatioPrefixLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {a a' : ℕ} (ha : Odd a) (ha' : Odd a') (m : ℤ) :
    Tendsto (fun x : ℝ => (2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
      (((Ioc 0 ⌊x⌋₊).filter (fun n =>
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n+1) : ℝ)=
          (2 : ℝ)^m*(a : ℝ)/(a' : ℝ)*(LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℝ))).card : ℝ))
      atTop (𝓝 (tauRatioConstant a a')) := by
  apply (tauRatioMarkedLimit hAS a a' m).congr
  intro x
  unfold normalizedPrefixCount exactPrefixCount
  congr 3
  ext n
  simp only [mem_filter]
  constructor
  · rintro ⟨hn, he⟩
    exact ⟨hn, (tauRatioExactEvent (Nat.ne_of_gt (mem_Ioc.mp hn).1) ha ha' m).mp he⟩
  · rintro ⟨hn, he⟩
    exact ⟨hn, (tauRatioExactEvent (Nat.ne_of_gt (mem_Ioc.mp hn).1) ha ha' m).mpr he⟩

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.tauRatioPrefixLimit
