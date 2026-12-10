import LambertDigits.Partial.OriginalPairConditions
import LambertDigits.Partial.OriginalWordPositivity
import LambertDigits.Partial.ModelConsequences
import LambertDigits.Pairs.Arithmetic.Endpoints

/-! # Complete natural laws of the original partially active series

Every scale is real and the arithmetic series, marks, exponent and phase
remain unchanged. The actual original pair criterion supplies the joint
counting and circle laws. The existing general full-support theorem supplies
positive mass for every word, including the exact reflection for signed data.
-/

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Correlation.Interface
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: thm:res-partial (Theorem 3.19(ii)) and thm:res-digits
(Theorem 3.6), the complete original counting, circle and natural word
conclusions, with positive phase and unrestricted frequencies.
-/
structure OriginalNaturalLaws {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r : ℕ) : Prop where
  jointCounting : ∀ R : ℕ, 0 < R → LambertDigits.Pairs.Arithmetic.OriginalJointCountingLaw d r R atTop
  allScale : d.allScaleLaw r
  phaseWords : d.naturalWordLaw r
  words : d.unrestrictedNaturalWordLaw r
  positivePhaseMass : ∀ ψ L v : ℕ, v < (c ^ r) ^ L → 0 < d.naturalWordMass r ψ L v
  positiveMeanMass : ∀ L v : ℕ, v < (c ^ r) ^ L →
    0 < (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t), d.naturalWordMass r ψ.val L v) /
      (LambertDigits.Binary.phasePeriod r t : ℝ)
  modelProperties : ∀ ψ : ℕ, ψ < LambertDigits.Binary.phasePeriod r t →
    IsProbabilityMeasure (d.circleMeasure r ψ) ∧
      NullSingletonClass (d.circleMeasure r ψ) ∧
      LambertDigits.Digits.Laws.circleFourier (d.circleMeasure r ψ) 1 ≠ 0
  notNormal : ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), positivity of the
literal unrestricted word mass after the finite average over phases.
-/
theorem originalNaturalMeanMassPositive {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) {r : ℕ} (hr : 0 < r)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t), d.naturalWordMass r ψ.val L v) /
      (LambertDigits.Binary.phasePeriod r t : ℝ) := by
  have hq : 0 < LambertDigits.Binary.phasePeriod r t := LambertDigits.Binary.phasePeriod_pos d.one_le_t
  apply div_pos _ (by exact_mod_cast hq)
  apply sum_pos
  · intro ψ _hψ
    exact originalNaturalWordMassPositive d (by omega) ψ.val L v hv
  · exact ⟨⟨0, hq⟩, mem_univ _⟩

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the common original
pair-to-natural-law adapter. No logarithmic averaging or exceptional
scale set is introduced, and every model word has positive mass.
-/
theorem originalNaturalLawsOfExcess {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r : ℕ) (hr : 0 < r)
    (hEx : ∀ R : ℕ, 0 < R → Tendsto (d.paperExcess r R) atTop (𝓝 0)) :
    OriginalNaturalLaws d r := by
  obtain ⟨hjoint, hall, hphase, hwords⟩ :=
    LambertDigits.Pairs.Arithmetic.naturalCollisionFrequencies d r hr hEx
  exact ⟨hjoint, hall, hphase, hwords,
    fun ψ L v hv => originalNaturalWordMassPositive d (by omega) ψ L v hv,
    fun L v hv => originalNaturalMeanMassPositive d hr L v hv,
    d.circleModelProperties (by omega), notNormalOfAllScaleLaw d (by omega) hall⟩

/-- Paper: thm:res-partial (Theorem 3.19(ii)), all original natural
laws for activity different from one half. The existing AS provider is
discharged separately in the assembly layer.
-/
theorem partialOriginalNaturalLaws {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (hAS : TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) (r : ℕ) (hr : 0 < r) :
    OriginalNaturalLaws d r :=
  originalNaturalLawsOfExcess d r hr (partialOriginalPaperExcess d hAS hhalf r hr)

/-- Paper: thm:res-partial (Theorem 3.19(ii)) and prop:half-import
(Proposition E.16(i)), the complete original natural laws in the half
case. The absolute mismatch constant precedes all data and base powers.
-/
theorem halfOriginalNaturalLaws (hHalf : HalfPolynomialCorrelationSource) :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∀ {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t),
      d.factors.κ₀ = (1 / 2 : ℝ) → ∀ A' : ℝ, 1 ≤ A' →
      (∀ᶠ X : ℝ in atTop,
        C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X) →
      ∀ r : ℕ, 0 < r → OriginalNaturalLaws d r := by
  obtain ⟨C_AS, hC, hEx⟩ := halfOriginalPaperExcess hHalf
  refine ⟨C_AS, hC, ?_⟩
  intro c t d hhalf A' hA' hDelta r hr
  exact originalNaturalLawsOfExcess d r hr (hEx d hhalf A' hA' hDelta r hr)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), both alternatives in
one common original natural-law head with one absolute half-case constant.
-/
theorem originalNaturalAlternatives (hAS : TheoremASPartialUniform)
    (hHalf : HalfPolynomialCorrelationSource) :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∀ {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t),
      (d.factors.κ₀ ≠ (1 / 2 : ℝ) ∨
        (d.factors.κ₀ = (1 / 2 : ℝ) ∧ ∃ A' : ℝ, 1 ≤ A' ∧
          ∀ᶠ X : ℝ in atTop,
            C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X)) →
      ∀ r : ℕ, 0 < r → OriginalNaturalLaws d r := by
  obtain ⟨C_AS, hC, hhalf⟩ := halfOriginalNaturalLaws hHalf
  refine ⟨C_AS, hC, ?_⟩
  intro c t d hcase r hr
  rcases hcase with hnot | ⟨heq, A', hA', hDelta⟩
  · exact partialOriginalNaturalLaws d hAS hnot r hr
  · exact hhalf d heq A' hA' hDelta r hr

/-- Paper: thm:res-partial (Theorem 3.19(ii)) and thm:res-digits
(Theorem 3.6(iii)), each original word has positive conditional natural
frequency with the exact phase normalization and signed model mass.
-/
theorem originalPositivePhaseWordNatural {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) {r : ℕ} (hLaw : OriginalNaturalLaws d r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < d.naturalWordMass r ψ L v ∧
      Tendsto (LambertDigits.Binary.phaseWordNaturalFrequency (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) L v) atTop
        (𝓝 (d.naturalWordMass r ψ L v)) :=
  ⟨hLaw.positivePhaseMass ψ L v hv, hLaw.phaseWords ψ hψ L v⟩

/-- Paper: thm:res-partial (Theorem 3.19(ii)) and thm:res-digits
(Theorem 3.6(iii)), each unrestricted original word frequency is the
positive finite average of the exact signed phase masses.
-/
theorem originalPositiveWordNatural {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) {r : ℕ} (hLaw : OriginalNaturalLaws d r)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t), d.naturalWordMass r ψ.val L v) /
      (LambertDigits.Binary.phasePeriod r t : ℝ) ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (c ^ r)
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) L v) atTop
        (𝓝 ((∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t), d.naturalWordMass r ψ.val L v) /
          (LambertDigits.Binary.phasePeriod r t : ℝ))) :=
  ⟨hLaw.positiveMeanMass L v hv, hLaw.words L v⟩

end LambertDigits.Partial
