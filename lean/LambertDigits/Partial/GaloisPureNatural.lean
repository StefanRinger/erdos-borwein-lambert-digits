import LambertDigits.Partial.GaloisPureData
import LambertDigits.Partial.OriginalNaturalLaws

/-! # Pure Galois natural laws outside degree two

The general statement retains the supplied pure factorization of the
actual ideal factors for arbitrary c>=2. The prime-base statements use
the already constructed actual GaloisPrimeData, including ramified factors.
The degree-two case is deliberately not included in these heads.
-/

noncomputable section
open Filter Finset
open scoped Classical NumberField BigOperators Topology
universe u
namespace LambertDigits.Partial
variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Paper: cor:galois-pure-resonance (Corollary G.7), all original
natural laws for every supplied pure factorization of the actual ideal
record in degree one or at least three.
-/
theorem galoisPureNaturalLaws (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r) :
    OriginalNaturalLaws d r := by
  apply partialOriginalNaturalLaws d hAS _ r hr
  rw [galoisPureDataActivity K d hdegree hactual]
  exact galoisDegreeActivityNeHalf K hnotTwo

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the actual
E_K(c^r) circle law through all real scales, for every original phase.
-/
theorem galoisPureCirclePhase (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
      (𝓝 (d.circleLaw r ψ)) := by
  have heq := galoisPureDataSeries K d hdegree hactual (c ^ r)
    (d.two_le_c.trans (Nat.le_self_pow hr.ne' c))
  simpa only [heq] using
    (galoisPureNaturalLaws K hAS d hdegree hactual hnotTwo r hr).allScale ψ hψ

/-- Paper: cor:galois-pure-resonance (Corollary G.7), every word
has positive natural frequency in each original position phase of the
actual ideal Lambert series, with its exact original model mass.
-/
theorem galoisPurePhaseWordNatural (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < d.naturalWordMass r ψ L v ∧
      Tendsto (LambertDigits.Binary.phaseWordNaturalFrequency (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (d.naturalWordMass r ψ L v)) := by
  have heq := galoisPureDataSeries K d hdegree hactual (c ^ r)
    (d.two_le_c.trans (Nat.le_self_pow hr.ne' c))
  simpa only [heq] using originalPositivePhaseWordNatural d
    (galoisPureNaturalLaws K hAS d hdegree hactual hnotTwo r hr) ψ hψ L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), each actual
unrestricted natural word frequency is the positive finite phase average.
-/
theorem galoisPureWordNatural (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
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
    (galoisPureNaturalLaws K hAS d hdegree hactual hnotTwo r hr) L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), nonnormality
of the actual pure ideal Lambert series outside the quadratic degree.
-/
theorem galoisPureNotNormal (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) := by
  have heq := galoisPureDataSeries K d hdegree hactual (c ^ r)
    (d.two_le_c.trans (Nat.le_self_pow hr.ne' c))
  simpa only [heq] using
    (galoisPureNaturalLaws K hAS d hdegree hactual hnotTwo r hr).notNormal

/-- Paper: cor:galois-pure-resonance (Corollary G.7), all original
natural laws for the concrete prime-base ideal data outside degree two.
The actual coefficient, exponent and unit mark are those already
identified by GaloisPrimeData.
-/
theorem galoisPrimeNaturalLaws (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r) :
    OriginalNaturalLaws (galoisPrimeData K c t hc ht hdegree) r :=
  galoisPureNaturalLaws K hAS _ hdegree rfl hnotTwo r hr

/-- Paper: cor:galois-pure-resonance (Corollary G.7), explicit
all-real-scale circle law for E_K(c^r) when c is prime and degree is not two.
-/
theorem galoisPrimeCirclePhase (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
      (𝓝 ((galoisPrimeData K c t hc ht hdegree).circleLaw r ψ)) :=
  galoisPureCirclePhase K hAS _ hdegree rfl hnotTwo r hr ψ hψ

/-- Paper: cor:galois-pure-resonance (Corollary G.7), positive
conditional natural frequencies for every word of the actual prime-base
ideal Lambert series, with no supplied factorization witness.
-/
theorem galoisPrimePhaseWordNatural (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ L v ∧
      Tendsto (LambertDigits.Binary.phaseWordNaturalFrequency (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ L v)) :=
  galoisPurePhaseWordNatural K hAS _ hdegree rfl hnotTwo r hr ψ hψ L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), positive
unrestricted natural frequencies of the actual prime-base ideal series.
-/
theorem galoisPrimeWordNatural (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t),
      (galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ.val L v) /
        (LambertDigits.Binary.phasePeriod r t : ℝ) ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (c ^ r)
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t),
          (galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ.val L v) /
            (LambertDigits.Binary.phasePeriod r t : ℝ))) :=
  galoisPureWordNatural K hAS _ hdegree rfl hnotTwo r hr L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), nonnormality
of the concrete prime-base ideal Lambert series outside degree two.
-/
theorem galoisPrimeNotNormal (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) :=
  galoisPureNotNormal K hAS (galoisPrimeData K c t hc ht hdegree)
    hdegree rfl hnotTwo r hr

end LambertDigits.Partial
