import LambertDigits.Applications.Natural.PisotLambert
import LambertDigits.Applications.Natural.GaloisClassification
import LambertDigits.Applications.Natural.GaloisDegreeOne
import LambertDigits.Distribution.FullyActive

/-! # Closed natural Pisot and Galois applications -/

noncomputable section
open Filter
open scoped NumberField Topology
universe u

namespace LambertDigits.Distribution

/-- Paper: cor:pisot-lambert-complete (Corollary 3.16), integer bases. Source: LambertDigits.Applications.Natural.pisotLambertIntegerClassification.
-/
theorem pisotLambertIntegerClassification (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Pisot.Transfer.erdosBorweinBeta (B : ℝ)) ↔
      ¬ LambertDigits.Pisot.Transfer.IsPositivePowerOfTwo (B : ℝ) :=
  LambertDigits.Applications.Natural.pisotLambertIntegerClassification theoremAS_fullyActive B hB

/-- Paper: cor:pisot-lambert-complete (Corollary 3.16), full greedy
Parry normality in every Pisot base, with no analytic premise. Source: LambertDigits.Applications.Natural.pisotLambertClassification.
-/
theorem pisotLambertClassification (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Transfer.erdosBorweinBeta β) ↔
      ¬ LambertDigits.Pisot.Transfer.IsPositivePowerOfTwo β :=
  LambertDigits.Applications.Natural.pisotLambertClassification theoremAS_fullyActive β hβ

/-- Paper: cor:pisot-lambert-complete (Corollary 3.16), the literal
companion-orbit Haar-genericity classification. Source: LambertDigits.Applications.Natural.pisotLambertTorusClassification.
-/
theorem pisotLambertTorusClassification (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Transfer.erdosBorweinBeta β) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
      ¬ LambertDigits.Pisot.Transfer.IsPositivePowerOfTwo β :=
  LambertDigits.Applications.Natural.pisotLambertTorusClassification theoremAS_fullyActive β hβ

/-- Paper: cor:galois (Corollary 9.13), the actual ideal-divisor
coefficients and their closed divergence-class witness. Source: LambertDigits.Applications.Natural.galoisCoefficientsInDivergenceClass.
-/
theorem galoisCoefficientsInDivergenceClass
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K] :
    LambertDigits.Normality.Divergence.IsMStarDiv (Module.finrank ℚ K + 1)
      (LambertDigits.Applications.Classical.idealDivisorCoefficients K) :=
  LambertDigits.Applications.Natural.galoisCoefficientsInDivergenceClass K

/-- Paper: cor:galois (Corollary 9.13), every integer base in the
assigned scope; the higher binary resonance is explicitly excluded. Source: LambertDigits.Applications.Natural.galoisIntegerClassificationExceptHigherBinaryResonance.
-/
theorem galoisIntegerClassificationExceptHigherBinaryResonance
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]
    (B : ℕ) (hB : 2 ≤ B)
    (hExcluded : ¬ (B = 2 ∧ ∃ s : ℕ, 2 ≤ s ∧ Module.finrank ℚ K + 1 = 2 ^ s)) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K (B : ℝ)) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent
        (Module.finrank ℚ K + 1) B :=
  LambertDigits.Applications.Natural.galoisIntegerClassificationExceptHigherBinaryResonance
    theoremAS_fullyActive K B hB hExcluded

/-- Paper: cor:galois (Corollary 9.13), full greedy Parry normality
in every noninteger Pisot base, with all Galois degrees retained. Source: LambertDigits.Applications.Natural.galoisPisotNormal.
-/
theorem galoisPisotNormal
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hnotint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Applications.Classical.idealLambertValue K β) :=
  LambertDigits.Applications.Natural.galoisPisotNormal K β hβ hnotint

/-- Paper: cor:galois (Corollary 9.13), the complete assigned
classification with no analytic premise. Only the integer clause carries
the requested exclusion B=2, [K:Q]+1=2^s, s≥2. Source: LambertDigits.Applications.Natural.galoisClassificationExceptHigherBinaryResonance.
-/
theorem galoisClassificationExceptHigherBinaryResonance
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K] :
    (∀ B : ℕ, 2 ≤ B →
      ¬ (B = 2 ∧ ∃ s : ℕ, 2 ≤ s ∧ Module.finrank ℚ K + 1 = 2 ^ s) →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K (B : ℝ)) ↔
        LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent
          (Module.finrank ℚ K + 1) B)) ∧
    (∀ β : ℝ, LambertDigits.Pisot.Geometry.IsPisot β → ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β →
      LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Applications.Classical.idealLambertValue K β)) :=
  LambertDigits.Applications.Natural.galoisClassificationExceptHigherBinaryResonance theoremAS_fullyActive K

/-- Paper: cor:galois-binary-degree-one (Corollary G.2), the certified
natural zero-digit frequency in degree one, with fully active AS discharged.
-/
theorem galoisDegreeOneZeroFrequency {K : Type u} [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 1) :
    Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 1 (LambertDigits.Applications.Classical.idealLambertValue K 2) 0)
      atTop (𝓝 LambertDigits.Certificates.pZeroErdosBorwein) ∧
    (50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
      LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ) :=
  LambertDigits.Applications.Natural.galoisDegreeOneZeroFrequency theoremAS_fullyActive hdegree

/-- Paper: cor:galois-binary-degree-one (Corollary G.2), the complete
natural degree-one statement, without any analytic premise.
-/
theorem galoisDegreeOne {K : Type u} [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 1) :
    Nonempty (K ≃+* ℚ) ∧
    LambertDigits.Applications.Classical.idealLambertValue K 2 = LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 ∧
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) ∧
    (Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 1 (LambertDigits.Applications.Classical.idealLambertValue K 2) 0)
      atTop (𝓝 LambertDigits.Certificates.pZeroErdosBorwein) ∧
      (50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
      LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ)) ∧
    ∀ R v : ℕ, v < 2 ^ R → ∃ p : ℝ, 0 < p ∧
      Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R (LambertDigits.Applications.Classical.idealLambertValue K 2) v)
        atTop (𝓝 p) :=
  LambertDigits.Applications.Natural.galoisDegreeOne theoremAS_fullyActive hdegree

end LambertDigits.Distribution

#check @LambertDigits.Distribution.pisotLambertIntegerClassification
#check @LambertDigits.Distribution.pisotLambertClassification
#check @LambertDigits.Distribution.pisotLambertTorusClassification
#check @LambertDigits.Distribution.galoisCoefficientsInDivergenceClass
#check @LambertDigits.Distribution.galoisIntegerClassificationExceptHigherBinaryResonance
#check @LambertDigits.Distribution.galoisPisotNormal
#check @LambertDigits.Distribution.galoisClassificationExceptHigherBinaryResonance
#print axioms LambertDigits.Distribution.pisotLambertIntegerClassification
#print axioms LambertDigits.Distribution.pisotLambertClassification
#print axioms LambertDigits.Distribution.pisotLambertTorusClassification
#print axioms LambertDigits.Distribution.galoisCoefficientsInDivergenceClass
#print axioms LambertDigits.Distribution.galoisIntegerClassificationExceptHigherBinaryResonance
#print axioms LambertDigits.Distribution.galoisPisotNormal
#print axioms LambertDigits.Distribution.galoisClassificationExceptHigherBinaryResonance

#check @LambertDigits.Distribution.galoisDegreeOneZeroFrequency
#print axioms LambertDigits.Distribution.galoisDegreeOneZeroFrequency
#check @LambertDigits.Distribution.galoisDegreeOne
#print axioms LambertDigits.Distribution.galoisDegreeOne
