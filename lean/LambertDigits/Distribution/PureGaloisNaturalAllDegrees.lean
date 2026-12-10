import LambertDigits.Partial.GaloisPureNaturalAllDegrees
import LambertDigits.Distribution.PureGaloisNatural
import LambertDigits.Distribution.QuadraticCharacterLaws

/-! # Closed pure Galois natural laws in every field degree

The actual degree-two character closes the former arithmetic gap. All
four inherited analytic providers are discharged, and the original
pure factorization and position phases are retained. -/
noncomputable section
open Filter Finset LambertDigits.Partial
open scoped Classical NumberField BigOperators Topology
universe u
namespace LambertDigits.Distribution
variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in every field degree, with all four inherited
analytic providers discharged.
-/
theorem galoisPureNaturalLawsAllDegrees 
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (r : ℕ) (hr : 0 < r) :
    OriginalNaturalLaws d r :=
  LambertDigits.Partial.galoisPureNaturalLawsAllDegrees K theoremASPartialUniform halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound d hdegree hactual r hr

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in every field degree, with all four inherited
analytic providers discharged.
-/
theorem galoisPureCirclePhaseAllDegrees 
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
      (𝓝 (d.circleLaw r ψ)) :=
  LambertDigits.Partial.galoisPureCirclePhaseAllDegrees K theoremASPartialUniform halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound d hdegree hactual r hr ψ hψ

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in every field degree, with all four inherited
analytic providers discharged.
-/
theorem galoisPurePhaseWordNaturalAllDegrees 
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < d.naturalWordMass r ψ L v ∧
      Tendsto (LambertDigits.Binary.phaseWordNaturalFrequency (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (d.naturalWordMass r ψ L v)) :=
  LambertDigits.Partial.galoisPurePhaseWordNaturalAllDegrees K theoremASPartialUniform halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound d hdegree hactual r hr ψ hψ L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in every field degree, with all four inherited
analytic providers discharged.
-/
theorem galoisPureWordNaturalAllDegrees 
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
          (LambertDigits.Binary.phasePeriod r t : ℝ))) :=
  LambertDigits.Partial.galoisPureWordNaturalAllDegrees K theoremASPartialUniform halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound d hdegree hactual r hr L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in every field degree, with all four inherited
analytic providers discharged.
-/
theorem galoisPureNotNormalAllDegrees 
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (r : ℕ) (hr : 0 < r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) :=
  LambertDigits.Partial.galoisPureNotNormalAllDegrees K theoremASPartialUniform halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound d hdegree hactual r hr

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in every field degree, with all four inherited
analytic providers discharged.
-/
theorem galoisPrimeNaturalLawsAllDegrees 
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (r : ℕ) (hr : 0 < r) :
    OriginalNaturalLaws (galoisPrimeData K c t hc ht hdegree) r :=
  LambertDigits.Partial.galoisPrimeNaturalLawsAllDegrees K theoremASPartialUniform halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound c t hc ht hdegree r hr

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in every field degree, with all four inherited
analytic providers discharged.
-/
theorem galoisPrimeCirclePhaseAllDegrees 
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
      (𝓝 ((galoisPrimeData K c t hc ht hdegree).circleLaw r ψ)) :=
  LambertDigits.Partial.galoisPrimeCirclePhaseAllDegrees K theoremASPartialUniform halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound c t hc ht hdegree r hr ψ hψ

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in every field degree, with all four inherited
analytic providers discharged.
-/
theorem galoisPrimePhaseWordNaturalAllDegrees 
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ L v ∧
      Tendsto (LambertDigits.Binary.phaseWordNaturalFrequency (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ L v)) :=
  LambertDigits.Partial.galoisPrimePhaseWordNaturalAllDegrees K theoremASPartialUniform halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound c t hc ht hdegree r hr ψ hψ L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in every field degree, with all four inherited
analytic providers discharged.
-/
theorem galoisPrimeWordNaturalAllDegrees 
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
  LambertDigits.Partial.galoisPrimeWordNaturalAllDegrees K theoremASPartialUniform halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound c t hc ht hdegree r hr L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in every field degree, with all four inherited
analytic providers discharged.
-/
theorem galoisPrimeNotNormalAllDegrees 
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (r : ℕ) (hr : 0 < r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) :=
  LambertDigits.Partial.galoisPrimeNotNormalAllDegrees K theoremASPartialUniform halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound c t hc ht hdegree r hr

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.galoisPureNaturalLawsAllDegrees
#print axioms LambertDigits.Distribution.galoisPureCirclePhaseAllDegrees
#print axioms LambertDigits.Distribution.galoisPurePhaseWordNaturalAllDegrees
#print axioms LambertDigits.Distribution.galoisPureWordNaturalAllDegrees
#print axioms LambertDigits.Distribution.galoisPureNotNormalAllDegrees
#print axioms LambertDigits.Distribution.galoisPrimeNaturalLawsAllDegrees
#print axioms LambertDigits.Distribution.galoisPrimeCirclePhaseAllDegrees
#print axioms LambertDigits.Distribution.galoisPrimePhaseWordNaturalAllDegrees
#print axioms LambertDigits.Distribution.galoisPrimeWordNaturalAllDegrees
#print axioms LambertDigits.Distribution.galoisPrimeNotNormalAllDegrees
