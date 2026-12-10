import LambertDigits.NumberFields.Binary.Endpoints
import LambertDigits.NumberFields.Words.PhasePrefixes
import LambertDigits.Foundations.Analytic.CircleWordPositivity
import LambertDigits.Applications.Extensions.NormalPowerTransfer

/-! # Positive natural word laws for binary number-field series

The existing field laws retain their actual coefficients and Poisson measures.
Full support is transferred from their already identified fully active model.
-/

noncomputable section
open Filter Finset MeasureTheory MeasureTheory.Measure
open scoped Classical Topology BigOperators NNReal

namespace LambertDigits.NumberFields.Words
open LambertDigits.Digits.Laws LambertDigits.Binary LambertDigits.NumberFields.Binary

/-- Paper  thm:fields-binary. Every original partially active circle
measure charges each nonempty open set.
-/
theorem circleMeasure_fullSupport {c t : ℕ}
    (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)
    {r : ℕ} (hr : 1 ≤ r) (ψ : ℕ) :
    IsOpenPosMeasure (d.circleMeasure r ψ) := by
  rw [d.circleMeasure_eq_proxy hr ψ]
  exact LambertDigits.Binary.proxyCircleMeasure_isOpenPosMeasure
    d.fullyActiveFactors d.two_le_c hr d.one_le_t ψ

/-- Paper  thm:fields-binary. Every valid word has strictly positive
mass under the original signed circle law in every phase.
-/
theorem naturalWordMass_pos {c t : ℕ}
    (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)
    {r : ℕ} (hr : 1 ≤ r) (ψ L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < d.naturalWordMass r ψ L v := by
  letI : IsOpenPosMeasure
      ((d.circleLaw r ψ : FiniteMeasure UnitAddCircle) : Measure UnitAddCircle) := by
    change IsOpenPosMeasure (d.circleMeasure r ψ)
    exact circleMeasure_fullSupport d hr ψ
  letI := LambertDigits.Foundations.Analytic.signedCircleLawOpenPos
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) (d.circleLaw r ψ)
  exact LambertDigits.Foundations.Analytic.circleWordMassPositive
    (signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff)
      (d.circleLaw r ψ))
    (pow_pos (by have := d.two_le_c; omega : 0 < c) r) L v hv

/-- Paper  thm:fields-binary. The original equal average over all
position phases gives every valid word a strictly positive mass.
-/
theorem meanNaturalWordMass_pos {c t : ℕ}
    (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)
    {r : ℕ} (hr : 1 ≤ r) (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (∑ ψ : Fin (phasePeriod r t), d.naturalWordMass r ψ.val L v) /
      (phasePeriod r t : ℝ) := by
  have hq : 0 < phasePeriod r t := phasePeriod_pos (r := r) d.one_le_t
  apply div_pos _ (by exact_mod_cast hq)
  apply sum_pos
  · intro ψ _hψ
    exact naturalWordMass_pos d hr ψ.val L v hv
  · exact ⟨⟨0, hq⟩, mem_univ _⟩

/-- Paper  thm:fields-binary. The existing actual word limits and
full support give positive conditional and unrestricted natural frequencies.
-/
theorem positive_natural_word_laws {c t : ℕ}
    (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)
    {r : ℕ} (hr : 1 ≤ r)
    (hword : d.naturalWordLaw r) (hmean : d.unrestrictedNaturalWordLaw r) :
    (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
      Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) L v) atTop
        (𝓝 (d.naturalWordMass r ψ L v)) ∧
      0 < d.naturalWordMass r ψ L v) ∧
    (∀ L v : ℕ, v < (c ^ r) ^ L →
      Tendsto (wordNaturalFrequency (c ^ r)
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) L v) atTop
        (𝓝 ((∑ ψ : Fin (phasePeriod r t), d.naturalWordMass r ψ.val L v) /
          (phasePeriod r t : ℝ))) ∧
      0 < (∑ ψ : Fin (phasePeriod r t), d.naturalWordMass r ψ.val L v) /
        (phasePeriod r t : ℝ)) := by
  constructor
  · intro ψ hψ L v hv
    exact ⟨hword ψ hψ L v, naturalWordMass_pos d hr ψ L v hv⟩
  · intro L v hv
    exact ⟨hmean L v, meanNaturalWordMass_pos d hr L v hv⟩

/-- Paper  thm:fields-binary. The four existing field cases give the
original binary laws without any additional parity or character assumption.
-/
theorem field_natural_word_laws (K : Type*) [Field K] [NumberField K]
    (h : HasBinaryValues K) (hdegree : 2 ≤ Module.finrank ℚ K) :
    (fieldData K h).allScaleLaw 1 ∧ (fieldData K h).naturalWordLaw 1 ∧
      (fieldData K h).unrestrictedNaturalWordLaw 1 := by
  rcases (fieldBinaryAction K h).cases_exhaustive with hI | hII | hIII | hIV
  · exact field_natural_laws_unbalanced K h hdegree hI.2 1 (by decide)
  · exact field_natural_laws_caseII K h hdegree hII
  · exact field_natural_laws_unbalanced K h hdegree hIII.2 1 (by decide)
  · exact field_natural_laws_caseIV K h hdegree hIV 1 (by decide)

/-- Paper  thm:fields-binary. The actual ideal-divisor series is
nonnegative, so its original circle law needs no sign reflection.
-/
theorem field_series_nonneg (K : Type*) [Field K] [NumberField K]
    (h : HasBinaryValues K) (B : ℕ) (hB : 2 ≤ B) :
    0 ≤ LambertDigits.Resonance.ZeroBlocks.seriesValue B (fieldData K h).factors.coeff := by
  rw [fieldData_series K h B hB, LambertDigits.Applications.Classical.idealLambertValue_eq_seriesValue K hB]
  unfold LambertDigits.Resonance.ZeroBlocks.seriesValue
  apply tsum_nonneg
  intro n
  unfold LambertDigits.Applications.Classical.idealDivisorCoefficients
  positivity

/-- Paper  thm:fields-binary. The word-cylinder mass under the
original, unreflected probability law of the given number field.
-/
def fieldWordMass (K : Type*) [Field K] [NumberField K]
    (h : HasBinaryValues K) (ψ L v : ℕ) : ℝ :=
  ((((fieldData K h).circleLaw 1 ψ)
    (circleCylinder ((v : ℝ) / (2 : ℝ) ^ L)
      (((v : ℝ) + 1) / (2 : ℝ) ^ L))) : ℝ≥0)

/-- Paper  thm:fields-binary. Positivity identifies the mass in the
existing natural law with the paper's original, unreflected cylinder mass.
-/
theorem field_naturalWordMass_eq (K : Type*) [Field K] [NumberField K]
    (h : HasBinaryValues K) (ψ L v : ℕ) :
    (fieldData K h).naturalWordMass 1 ψ L v = fieldWordMass K h ψ L v := by
  have hn := field_series_nonneg K h 2 (by decide)
  simp only [Law.PartiallyActiveData.naturalWordMass, fieldWordMass,
    pow_one, signedCircleLaw, if_pos hn, Nat.cast_ofNat]

/-- Paper  thm:fields-binary. Positive conditional and overall word
frequencies of the actual non-Galois ideal Lambert value, with its original
circle laws, full support, and nonnormality in every positive power of two.
-/
theorem binary_field_positive_word_laws
    (K : Type*) [Field K] [NumberField K]
    (hNG : ¬ IsGalois ℚ K) (h : HasBinaryValues K) :
    (∀ ψ : ℕ, ψ < phasePeriod 1 (fieldBinaryAction K h).gcd →
      Tendsto (exactPhaseEmpirical 2 (phasePeriod 1 (fieldBinaryAction K h).gcd) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K 2)) atTop
        (𝓝 ((fieldData K h).circleLaw 1 ψ)) ∧
      Tendsto (exactPhasePrefixEmpirical 2
        (phasePeriod 1 (fieldBinaryAction K h).gcd) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K 2)) atTop
        (𝓝 ((fieldData K h).circleLaw 1 ψ))) ∧
    (∀ ψ : ℕ, ψ < phasePeriod 1 (fieldBinaryAction K h).gcd →
      IsProbabilityMeasure ((fieldData K h).circleMeasure 1 ψ) ∧
      NullSingletonClass ((fieldData K h).circleMeasure 1 ψ) ∧
      IsOpenPosMeasure ((fieldData K h).circleMeasure 1 ψ) ∧
      circleFourier ((fieldData K h).circleMeasure 1 ψ) 1 ≠ 0) ∧
    (∀ ψ : ℕ, ψ < phasePeriod 1 (fieldBinaryAction K h).gcd →
      ∀ L v : ℕ, v < 2 ^ L →
      Tendsto (phaseWordNaturalFrequency 2
        (phasePeriod 1 (fieldBinaryAction K h).gcd) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K 2) L v) atTop
        (𝓝 (fieldWordMass K h ψ L v)) ∧
      0 < fieldWordMass K h ψ L v) ∧
    (∀ L v : ℕ, v < 2 ^ L →
      Tendsto (wordNaturalFrequency 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) L v)
        atTop (𝓝 ((∑ ψ : Fin (phasePeriod 1 (fieldBinaryAction K h).gcd),
          fieldWordMass K h ψ.val L v) /
            (phasePeriod 1 (fieldBinaryAction K h).gcd : ℝ))) ∧
      0 < (∑ ψ : Fin (phasePeriod 1 (fieldBinaryAction K h).gcd),
        fieldWordMass K h ψ.val L v) /
          (phasePeriod 1 (fieldBinaryAction K h).gcd : ℝ)) ∧
    (∀ a : ℕ, 1 ≤ a →
      ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (2 ^ a) (LambertDigits.Applications.Classical.idealLambertValue K 2)) := by
  have hlaws := field_natural_word_laws K h (degree_ge_two_of_not_galois K hNG)
  have hpositive := positive_natural_word_laws (fieldData K h)
    (by decide : 1 ≤ 1) hlaws.2.1 hlaws.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ
    have hq : 0 < phasePeriod 1 (fieldBinaryAction K h).gcd :=
      phasePeriod_pos (r := 1) (fieldData K h).one_le_t
    let ν : ProbabilityMeasure UnitAddCircle :=
      ⟨(fieldData K h).circleMeasure 1 ψ, (fieldData_modelProperties K h ψ hψ).1⟩
    have hν : ν.toFiniteMeasure = (fieldData K h).circleLaw 1 ψ := by
      apply Subtype.ext
      rfl
    have hs : Tendsto (phaseEmpirical 2
        (phasePeriod 1 (fieldBinaryAction K h).gcd) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K 2)) atTop (𝓝 ν.toFiniteMeasure) := by
      rw [hν]
      simpa only [pow_one, fieldData_series K h 2 (by decide), Nat.cast_ofNat]
        using hlaws.1 ψ hψ
    simpa only [hν] using
      And.intro (exactPhaseEmpirical_tendsto hq hψ le_rfl hs)
        (exactPhasePrefixEmpirical_tendsto hq hψ hs)
  · intro ψ hψ
    obtain ⟨hprob, hatom, hfourier⟩ := fieldData_modelProperties K h ψ hψ
    exact ⟨hprob, hatom, circleMeasure_fullSupport (fieldData K h) (by decide) ψ,
      hfourier⟩
  · intro ψ hψ L v hv
    have hh := hpositive.1 ψ hψ L v (by simpa only [pow_one] using hv)
    simpa only [pow_one, fieldData_series K h 2 (by decide), Nat.cast_ofNat, field_naturalWordMass_eq] using hh
  · intro L v hv
    have hh := hpositive.2 L v (by simpa only [pow_one] using hv)
    simpa only [pow_one, fieldData_series K h 2 (by decide), Nat.cast_ofNat, field_naturalWordMass_eq] using hh
  · intro a ha hnormal
    exact idealLambert_notNormal_nonGalois K hNG h
      ((LambertDigits.Applications.Extensions.normalIffPositivePower (by decide : 2 ≤ 2) ha
        (LambertDigits.Applications.Classical.idealLambertValue K 2)).mpr hnormal)

end LambertDigits.NumberFields.Words

#print axioms LambertDigits.NumberFields.Words.circleMeasure_fullSupport
#print axioms LambertDigits.NumberFields.Words.naturalWordMass_pos
#print axioms LambertDigits.NumberFields.Words.meanNaturalWordMass_pos
#print axioms LambertDigits.NumberFields.Words.positive_natural_word_laws
#print axioms LambertDigits.NumberFields.Words.field_natural_word_laws
#print axioms LambertDigits.NumberFields.Words.field_series_nonneg
#print axioms LambertDigits.NumberFields.Words.field_naturalWordMass_eq
#print axioms LambertDigits.NumberFields.Words.binary_field_positive_word_laws
