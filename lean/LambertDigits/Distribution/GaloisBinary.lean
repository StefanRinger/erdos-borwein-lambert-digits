import LambertDigits.Partial.GaloisNatural
import LambertDigits.Distribution.PartiallyActive

/-! # Closed natural Galois conclusions in the original coefficients -/
noncomputable section
open Filter MeasureTheory
open scoped Classical NumberField Topology BigOperators
universe u
namespace LambertDigits.Distribution
variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Paper: cor:galois-binary (Corollary G.4), original odd-part pair
excess on all real scales.
-/
theorem galoisBinaryOriginalExcess
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ R : ℕ, 0 < R → Tendsto
      ((LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).paperExcess r R)
      atTop (𝓝 0) :=
  LambertDigits.Partial.galoisBinaryOriginalExcess K theoremASPartialUniform s hs hdegree r hr

/-- Paper: cor:galois-binary (Corollary G.4), all original marked
hitting laws, circle laws and natural word laws, with no correlation
premise.
-/
theorem galoisBinaryNaturalLaws
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) :
    (∀ R : ℕ, 0 < R → LambertDigits.Pairs.Arithmetic.OriginalJointCountingLaw
      (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree) r R atTop) ∧
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).allScaleLaw r ∧
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).naturalWordLaw r ∧
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).unrestrictedNaturalWordLaw r :=
  LambertDigits.Partial.galoisBinaryNaturalLaws K theoremASPartialUniform s hs hdegree r hr

/-- Paper: cor:galois-binary (Corollary G.4), positive conditional
natural word frequencies of the actual ideal Lambert value.
-/
theorem galoisBinaryPhaseWordNatural
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r s)
    (L v : ℕ) (hv : v < (2 ^ r) ^ L) :
    0 < LambertDigits.Partial.galoisBinaryWordMass K s hs hdegree r ψ L v ∧
      Tendsto (LambertDigits.Binary.phaseWordNaturalFrequency (2 ^ r) (LambertDigits.Binary.phasePeriod r s) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K ((2 ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (LambertDigits.Partial.galoisBinaryWordMass K s hs hdegree r ψ L v)) :=
  LambertDigits.Partial.galoisBinaryPhaseWordNatural K theoremASPartialUniform
    s hs hdegree r hr ψ hψ L v hv

/-- Paper: cor:galois-binary (Corollary G.4), positive unrestricted
natural word frequencies, with the original finite phase average.
-/
theorem galoisBinaryWordNatural
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) (hv : v < (2 ^ r) ^ L) :
    0 < (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r s),
      LambertDigits.Partial.galoisBinaryWordMass K s hs hdegree r ψ.val L v) /
      (LambertDigits.Binary.phasePeriod r s : ℝ) ∧
    Tendsto (LambertDigits.Binary.wordNaturalFrequency (2 ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((2 ^ r : ℕ) : ℝ)) L v) atTop
      (𝓝 ((∑ ψ : Fin (LambertDigits.Binary.phasePeriod r s),
        LambertDigits.Partial.galoisBinaryWordMass K s hs hdegree r ψ.val L v) /
          (LambertDigits.Binary.phasePeriod r s : ℝ))) :=
  LambertDigits.Partial.galoisBinaryWordNatural K theoremASPartialUniform
    s hs hdegree r hr L v hv

/-- Paper: cor:galois-binary (Corollary G.4), nonnormality in every
fixed power-of-two base.
-/
theorem galoisBinaryNotNormal
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (2 ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((2 ^ r : ℕ) : ℝ)) :=
  LambertDigits.Partial.galoisBinaryNotNormal K theoremASPartialUniform s hs hdegree r hr

/-- Paper: cor:galois-binary (Corollary G.4), all original model
properties.
-/
alias galoisBinaryModelProperties := LambertDigits.Partial.galoisBinaryModelProperties

/-- Paper: cor:galois-binary (Corollary G.4), the literal means
s*pi_(u,-(psi+j)) with the Lean column numbered j+1.
-/
alias galoisBinaryPoissonRate := LambertDigits.Partial.galoisBinaryPoissonRate

/-- Paper: cor:galois-binary (Corollary G.4), the correlation-free
all-scale bound for the actual integers missed by n-v₂(g_K(n)).
-/
alias galoisBinaryVoidEveryScale := LambertDigits.Partial.galoisBinaryVoidEveryScale

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.galoisBinaryOriginalExcess
#print axioms LambertDigits.Distribution.galoisBinaryNaturalLaws
#print axioms LambertDigits.Distribution.galoisBinaryPhaseWordNatural
#print axioms LambertDigits.Distribution.galoisBinaryWordNatural
#print axioms LambertDigits.Distribution.galoisBinaryNotNormal
#print axioms LambertDigits.Distribution.galoisBinaryModelProperties
#print axioms LambertDigits.Distribution.galoisBinaryPoissonRate
#print axioms LambertDigits.Distribution.galoisBinaryVoidEveryScale
