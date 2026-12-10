import LambertDigits.Applications.Natural.GaloisDegreeOneBase
import LambertDigits.Applications.Natural.PisotBinaryLaw

/-! # Natural binary laws for degree-one ideal Lambert series -/

noncomputable section
open Filter
open scoped Topology NumberField
universe u

namespace LambertDigits.Applications.Natural
open LambertDigits.Applications.Classical

variable {K : Type u} [Field K] [NumberField K]

/-- Paper: cor:galois-binary-degree-one (Corollary G.2).
A degree-one number field is isomorphic to the rational field.
-/
theorem degreeOneRationalEquivalence (hdegree : Module.finrank ℚ K = 1) :
    Nonempty (K ≃+* ℚ) :=
  ⟨(RingEquiv.ofBijective (algebraMap ℚ K)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdegree)).symm⟩

/-- Paper: cor:galois-binary-degree-one (Corollary G.2), nonnormality.
-/
theorem galoisDegreeOneNotNormal (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (hdegree : Module.finrank ℚ K = 1) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (idealLambertValue K 2) := by
  rw [idealLambertValue_degree_one_two_eq hdegree]
  exact erdosBorweinNotNormalFromNaturalWordLaw hAS

/-- Paper: cor:galois-binary-degree-one (Corollary G.2), the actual
natural frequency of every finite binary word and its positive bounds.
-/
theorem galoisDegreeOneWordLaw (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (hdegree : Module.finrank ℚ K = 1) (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R (idealLambertValue K 2) v) atTop
      (𝓝 ((LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
          (LambertDigits.Digits.Laws.binaryWordInterval R v))) ∧
    LambertDigits.Digits.Laws.binaryParityLower ^ R ≤
      (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
          (LambertDigits.Digits.Laws.binaryWordInterval R v) ∧
    (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
          (LambertDigits.Digits.Laws.binaryWordInterval R v) ≤ LambertDigits.Digits.Laws.binaryParityUpper ^ R := by
  rw [idealLambertValue_degree_one_two_eq hdegree]
  exact LambertDigits.Correlation.Natural.erdosBorwein_word_law_nat hAS R v hv

/-- Paper: cor:galois-binary-degree-one (Corollary G.2), strictly
positive natural frequencies.
-/
theorem galoisDegreeOnePositiveWordFrequency (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (hdegree : Module.finrank ℚ K = 1) (R v : ℕ) (hv : v < 2 ^ R) :
    ∃ p : ℝ, 0 < p ∧
      Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R (idealLambertValue K 2) v)
        atTop (𝓝 p) := by
  have h := galoisDegreeOneWordLaw hAS hdegree R v hv
  exact ⟨_, (pow_pos LambertDigits.Digits.Laws.binaryParityLower_pos R).trans_le h.2.1, h.1⟩

end LambertDigits.Applications.Natural
