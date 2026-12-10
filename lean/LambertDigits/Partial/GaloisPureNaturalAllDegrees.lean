import LambertDigits.Partial.GaloisPureNatural
import LambertDigits.Partial.QuadraticFieldMismatch

/-! # Complete pure Galois natural laws in every field degree

The degree-two branch uses the constructed actual split-prime character
and the proved half-density mismatch theorem. All other degrees retain
the existing original natural-law provider. The supplied pure factorization,
actual coefficients, exponents, unit marks and phases remain unchanged. -/

noncomputable section
open Filter Finset
open scoped Classical NumberField BigOperators Topology
universe u
namespace LambertDigits.Partial
variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Paper: cor:galois-pure-resonance (Corollary G.7), all original
natural laws for every supplied pure factorization of the actual ideal
record in every field degree, including degree two.
-/
theorem galoisPureNaturalLawsAllDegrees (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (r : ℕ) (hr : 0 < r) :
    OriginalNaturalLaws d r := by
  by_cases hTwo : Module.finrank ℚ K = 2
  · obtain ⟨C_AS, _, hLaw⟩ := halfOriginalNaturalLaws hHalf
    have hhalf : d.factors.κ₀ = (1 / 2 : ℝ) := by
      rw [galoisPureDataActivity K d hdegree hactual, hTwo]
      norm_num
    have hset : d.factors.P₀ = LambertDigits.Applications.Classical.idealCompletelySplitPrimes K := by
      rw [hactual]
      rfl
    apply hLaw d hhalf 1 (by norm_num) ?_ r hr
    rw [hset]
    exact quadraticFieldMismatchDominatesLog K hTwo hTransfer hQuotient 1 C_AS
  · exact galoisPureNaturalLaws K hAS d hdegree hactual hTwo r hr

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the actual
E_K(c^r) circle law through all real scales, for every original phase.
-/
theorem galoisPureCirclePhaseAllDegrees (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
      (𝓝 (d.circleLaw r ψ)) := by
  have heq := galoisPureDataSeries K d hdegree hactual (c ^ r)
    (d.two_le_c.trans (Nat.le_self_pow hr.ne' c))
  simpa only [heq] using
    (galoisPureNaturalLawsAllDegrees K hAS hHalf hTransfer hQuotient d hdegree hactual r hr).allScale ψ hψ

/-- Paper: cor:galois-pure-resonance (Corollary G.7), every word
has positive natural frequency in each original position phase of the
actual ideal Lambert series, with its exact original model mass.
-/
theorem galoisPurePhaseWordNaturalAllDegrees (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < d.naturalWordMass r ψ L v ∧
      Tendsto (LambertDigits.Binary.phaseWordNaturalFrequency (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (d.naturalWordMass r ψ L v)) := by
  have heq := galoisPureDataSeries K d hdegree hactual (c ^ r)
    (d.two_le_c.trans (Nat.le_self_pow hr.ne' c))
  simpa only [heq] using originalPositivePhaseWordNatural d
    (galoisPureNaturalLawsAllDegrees K hAS hHalf hTransfer hQuotient d hdegree hactual r hr) ψ hψ L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), each actual
unrestricted natural word frequency is the positive finite phase average.
-/
theorem galoisPureWordNaturalAllDegrees (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (r : ℕ) (hr : 0 < r)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t), d.naturalWordMass r ψ.val L v) /
      (LambertDigits.Binary.phasePeriod r t : ℝ) ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (c ^ r)
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t), d.naturalWordMass r ψ.val L v) /
          (LambertDigits.Binary.phasePeriod r t : ℝ))) := by
  have heq := galoisPureDataSeries K d hdegree hactual (c ^ r)
    (d.two_le_c.trans (Nat.le_self_pow hr.ne' c))
  simpa only [heq] using originalPositiveWordNatural d
    (galoisPureNaturalLawsAllDegrees K hAS hHalf hTransfer hQuotient d hdegree hactual r hr) L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), nonnormality
of the actual pure ideal Lambert series in every field degree.
-/
theorem galoisPureNotNormalAllDegrees (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (r : ℕ) (hr : 0 < r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) := by
  have heq := galoisPureDataSeries K d hdegree hactual (c ^ r)
    (d.two_le_c.trans (Nat.le_self_pow hr.ne' c))
  simpa only [heq] using
    (galoisPureNaturalLawsAllDegrees K hAS hHalf hTransfer hQuotient d hdegree hactual r hr).notNormal

/-- Paper: cor:galois-pure-resonance (Corollary G.7), all original
natural laws for the concrete prime-base ideal data in every field degree.
The actual coefficient, exponent and unit mark are those already
identified by GaloisPrimeData.
-/
theorem galoisPrimeNaturalLawsAllDegrees (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (r : ℕ) (hr : 0 < r) :
    OriginalNaturalLaws (galoisPrimeData K c t hc ht hdegree) r :=
  galoisPureNaturalLawsAllDegrees K hAS hHalf hTransfer hQuotient _ hdegree rfl r hr

/-- Paper: cor:galois-pure-resonance (Corollary G.7), explicit
all-real-scale circle law for E_K(c^r) when c is prime, with no excluded field degree.
-/
theorem galoisPrimeCirclePhaseAllDegrees (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
      (𝓝 ((galoisPrimeData K c t hc ht hdegree).circleLaw r ψ)) :=
  galoisPureCirclePhaseAllDegrees K hAS hHalf hTransfer hQuotient _ hdegree rfl r hr ψ hψ

/-- Paper: cor:galois-pure-resonance (Corollary G.7), positive
conditional natural frequencies for every word of the actual prime-base
ideal Lambert series, with no supplied factorization witness.
-/
theorem galoisPrimePhaseWordNaturalAllDegrees (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ L v ∧
      Tendsto (LambertDigits.Binary.phaseWordNaturalFrequency (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ L v)) :=
  galoisPurePhaseWordNaturalAllDegrees K hAS hHalf hTransfer hQuotient _ hdegree rfl r hr ψ hψ L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), positive
unrestricted natural frequencies of the actual prime-base ideal series.
-/
theorem galoisPrimeWordNaturalAllDegrees (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (r : ℕ) (hr : 0 < r)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t),
      (galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ.val L v) /
        (LambertDigits.Binary.phasePeriod r t : ℝ) ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (c ^ r)
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t),
          (galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ.val L v) /
            (LambertDigits.Binary.phasePeriod r t : ℝ))) :=
  galoisPureWordNaturalAllDegrees K hAS hHalf hTransfer hQuotient _ hdegree rfl r hr L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), nonnormality
of the concrete prime-base ideal Lambert series in every field degree.
-/
theorem galoisPrimeNotNormalAllDegrees (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (r : ℕ) (hr : 0 < r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) :=
  galoisPureNotNormalAllDegrees K hAS hHalf hTransfer hQuotient (galoisPrimeData K c t hc ht hdegree)
    hdegree rfl r hr

end LambertDigits.Partial

#print axioms LambertDigits.Partial.galoisPureNaturalLawsAllDegrees
#print axioms LambertDigits.Partial.galoisPureCirclePhaseAllDegrees
#print axioms LambertDigits.Partial.galoisPurePhaseWordNaturalAllDegrees
#print axioms LambertDigits.Partial.galoisPureWordNaturalAllDegrees
#print axioms LambertDigits.Partial.galoisPureNotNormalAllDegrees
#print axioms LambertDigits.Partial.galoisPrimeNaturalLawsAllDegrees
#print axioms LambertDigits.Partial.galoisPrimeCirclePhaseAllDegrees
#print axioms LambertDigits.Partial.galoisPrimePhaseWordNaturalAllDegrees
#print axioms LambertDigits.Partial.galoisPrimeWordNaturalAllDegrees
#print axioms LambertDigits.Partial.galoisPrimeNotNormalAllDegrees
