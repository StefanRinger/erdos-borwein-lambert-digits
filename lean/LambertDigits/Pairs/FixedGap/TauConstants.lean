import LambertDigits.Pairs.FixedGap.TauEvents
import LambertDigits.Pairs.FixedGap.Endpoints

/-! # The actual odd-ratio density constants of τ -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), cτ,a/a′ is the actual
natural density of the specified odd-part event. It contains no binary shift. -/
def tauRatioConstant (a a' : ℕ) : ℝ :=
  Classical.choose (phaseDensityExists tauFactors 1 0 (tauOddRatioSet a a'))

/-- Paper: cor:single-gap (Corollary 4.7), the same actual phase
density works for every signed binary exponent m. -/
theorem tauRatioConstantPhaseDensity (a a' : ℕ) (m : ℤ) :
    HasPhaseDensity tauFactors 1 m (tauOddRatioSet a a') (tauRatioConstant a a') := by
  have h := Classical.choose_spec (phaseDensityExists tauFactors 1 0 (tauOddRatioSet a a'))
  change HasPhaseDensity tauFactors 1 0 (tauOddRatioSet a a') (tauRatioConstant a a') at h
  apply h.congr
  intro x
  unfold phaseFrequency
  congr 3
  ext n
  simp [phaseEvent]

/-- Paper: cor:single-gap (Corollary 4.7), the constant's defining
natural density uses the literal odd part of τ on all real prefixes. -/
theorem tauRatioConstantDensity (a a' : ℕ) :
    Tendsto (fun x : ℝ =>
      (((Ioc 0 ⌊x⌋₊).filter
        (fun n => a'*LambertDigits.Digits.Laws.markU (n+1)=a*LambertDigits.Digits.Laws.markU n)).card : ℝ)/x)
      atTop (𝓝 (tauRatioConstant a a')) := by
  apply (tauRatioConstantPhaseDensity a a' 0).congr
  intro x
  unfold phaseFrequency
  congr 3
  ext n
  simp only [mem_filter]
  constructor
  · rintro ⟨hn, he⟩
    exact ⟨hn, (tauPhaseEvent (Nat.ne_of_gt (mem_Ioc.mp hn).1) a a' 0).mp he⟩
  · rintro ⟨hn, he⟩
    exact ⟨hn, (tauPhaseEvent (Nat.ne_of_gt (mem_Ioc.mp hn).1) a a' 0).mpr he⟩

/-- Paper: cor:single-gap (Corollary 4.7), the exact τ marked
asymptotic has the same constant for every binary exponent. -/
theorem tauRatioMarkedLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (a a' : ℕ) (m : ℤ) :
    Tendsto (normalizedPrefixCount tauFactors 1 m (tauOddRatioSet a a'))
      atTop (𝓝 (tauRatioConstant a a')) := by
  obtain ⟨κ, hκ, h⟩ := singleGapOnEveryRealScale hAS tauFactors 1 (by decide) m (tauOddRatioSet a a')
  have he : κ=tauRatioConstant a a' := tendsto_nhds_unique hκ (tauRatioConstantPhaseDensity a a' m)
  simpa only [he] using h

/-- Paper: cor:single-gap (Corollary 4.7), the literal τ(n)=τ(n+1)
prefix asymptotic. Positivity of its actual density is a separate arithmetic step. -/
theorem tauEqualityPrefixLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto (fun x : ℝ => (2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
      (((Ioc 0 ⌊x⌋₊).filter
        (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.tau n=LambertDigits.Digits.Foundation.BinaryObstruction.tau (n+1))).card : ℝ))
      atTop (𝓝 (tauRatioConstant 1 1)) := by
  apply (tauRatioMarkedLimit hAS 1 1 0).congr
  intro x
  unfold normalizedPrefixCount exactPrefixCount
  congr 3
  ext n
  simp only [mem_filter]
  constructor
  · rintro ⟨hn, he⟩
    exact ⟨hn, (tauEqualityExactEvent (Nat.ne_of_gt (mem_Ioc.mp hn).1)).mp he⟩
  · rintro ⟨hn, he⟩
    exact ⟨hn, (tauEqualityExactEvent (Nat.ne_of_gt (mem_Ioc.mp hn).1)).mpr he⟩

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.tauRatioConstantDensity
#print axioms LambertDigits.Pairs.FixedGap.tauRatioMarkedLimit
#print axioms LambertDigits.Pairs.FixedGap.tauEqualityPrefixLimit
