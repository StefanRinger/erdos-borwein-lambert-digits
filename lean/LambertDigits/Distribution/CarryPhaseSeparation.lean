import LambertDigits.Distribution.FullyActive
import LambertDigits.Applications.Extensions.D4FiniteSeparation
import LambertDigits.Applications.Extensions.D4NaturalSeparation
import LambertDigits.Foundations.Canonical.Binary.ProxyFullSupport

/-! # The complete literal d4 phase-separation conclusion

. Only this thin assembly consumes the already
closed AS theorem. All circle and Fourier symbols denote the actual
original d4 law. The first digit position h is one-based and all
natural frequency limits run over the literal real scale X.
-/

noncomputable section
open Filter MeasureTheory LambertDigits.Applications.Extensions
open scoped Classical BigOperators Topology
namespace LambertDigits.Distribution

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the complete
original laws are probability measures, atomless and positive on every
nonempty open set.
-/
theorem d4CircleModelProperties (ψ : ℕ) :
    IsProbabilityMeasure (d4Circle ψ) ∧
      NullSingletonClass (d4Circle ψ) ∧
      Measure.IsOpenPosMeasure (d4Circle ψ) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · exact LambertDigits.Binary.proxyCircleMeasure_nullSingletonClass
      (c := 2) (r := 1) (t := 2) d4Data
      (by norm_num) (by norm_num) (by norm_num) ψ
  · exact LambertDigits.Binary.proxyCircleMeasure_isOpenPosMeasure
      (c := 2) (r := 1) (t := 2) d4Data
      (by norm_num) (by norm_num) (by norm_num) ψ

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the exact full
Fourier coefficients are nonzero at every integer frequency.
-/
theorem d4FourierNonvanishing (ψ : ℕ) (k : ℤ) : d4Fourier ψ k ≠ 0 :=
  LambertDigits.Applications.Extensions.d4FourierNonzero ψ k

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the quantitative
full Fourier-tail contract with its original moment input discharged.
-/
theorem d4AlternatingFourierTail :
    D4AlternatingFourierTail d4Fourier d4MarkDensity :=
  d4AlternatingFourierTailOfMoment LambertDigits.Applications.Extensions.d4FullMarkMomentBound

/-- Paper: eq:d4-finite-separation (Equation D.2), the literal
finite logarithmic quotient separation for the genuine full laws.
-/
theorem d4FiniteFourierSeparation :
    (1 / 5 : ℝ) <
      (∑ k ∈ Finset.range (2 ^ 20), (-1 : ℝ)^k *
        Real.log (‖d4Fourier 0 k‖ / ‖d4Fourier 1 k‖)) / (2 : ℝ)^20 :=
  LambertDigits.Applications.Extensions.d4FourierSeparation

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the complete
original circle laws differ after all carries.
-/
theorem d4CircleSeparation : d4Circle 0 ≠ d4Circle 1 :=
  LambertDigits.Applications.Extensions.d4CircleLawsDifferent

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every actual
valid word has positive original-model probability. This is the existing
general full-support conclusion.
-/
theorem d4WordMassPositive (ψ L v : ℕ) (hv : v < 2 ^ L) :
    0 < d4WordMass ψ L v := by
  have h := LambertDigits.Binary.proxyCircleLaw_word_mass_pos
    (c := 2) (r := 1) (t := 2) d4Data
    (by norm_num) (by norm_num) (by norm_num) ψ L v
    (by simpa only [pow_one] using hv)
  simpa only [pow_one, Nat.cast_ofNat, d4WordMass, d4Circle,
    LambertDigits.Binary.proxyCircleLaw, FiniteMeasure.mk_apply,
    ENNReal.coe_toNNReal_eq_toReal, Measure.real] using h

/-- Paper: prop:carry-phase-d4 (Proposition D.2), all actual
starting-parity word frequencies converge naturally through real scales.
-/
theorem d4StartingParityNaturalWord (a : ℕ) (ha : a < 2) (L v : ℕ) :
    Tendsto (binaryStartingParityFrequency a d4Value L v)
      atTop (𝓝 (d4WordMass ((a + 1) % 2) L v)) :=
  LambertDigits.Applications.Extensions.d4StartingParityWordNatural theoremAS_fullyActive a ha L v

/-- Paper: prop:carry-phase-d4 (Proposition D.2), a genuine
nonempty binary word has different positive natural frequencies at even
and odd first-digit positions of the actual d4 series.
-/
theorem d4DifferentNaturalWord :
    ∃ L v : ℕ, 0 < L ∧ v < 2 ^ L ∧
      0 < d4WordMass 0 L v ∧ 0 < d4WordMass 1 L v ∧
      d4WordMass 0 L v ≠ d4WordMass 1 L v ∧
      Tendsto (binaryStartingParityFrequency 0 d4Value L v)
        atTop (𝓝 (d4WordMass 1 L v)) ∧
      Tendsto (binaryStartingParityFrequency 1 d4Value L v)
        atTop (𝓝 (d4WordMass 0 L v)) := by
  obtain ⟨k, hk⟩ := d4FourierWitness
  obtain ⟨L, v, hL, hv, hmass, heven, hodd⟩ :=
    d4DifferentNaturalWordOfFourierNe theoremAS_fullyActive k hk
  exact ⟨L, v, hL, hv, d4WordMassPositive 0 L v hv,
    d4WordMassPositive 1 L v hv, hmass, heven, hodd⟩

/-- Paper: prop:carry-phase-d4 (Proposition D.2) and
 eq:d4-finite-separation (Equation D.2), the complete literal conclusion:
finite logarithmic separation, different full laws, and a nonempty actual
word with different natural frequencies on the two starting parities.
-/
theorem d4CarryPhaseConclusion :
    (1 / 5 : ℝ) <
      (∑ k ∈ Finset.range (2 ^ 20), (-1 : ℝ)^k *
        Real.log (‖d4Fourier 0 k‖ / ‖d4Fourier 1 k‖)) / (2 : ℝ)^20 ∧
    d4Circle 0 ≠ d4Circle 1 ∧
    ∃ L v : ℕ, 0 < L ∧ v < 2 ^ L ∧
      0 < d4WordMass 0 L v ∧ 0 < d4WordMass 1 L v ∧
      d4WordMass 0 L v ≠ d4WordMass 1 L v ∧
      Tendsto (binaryStartingParityFrequency 0 d4Value L v)
        atTop (𝓝 (d4WordMass 1 L v)) ∧
      Tendsto (binaryStartingParityFrequency 1 d4Value L v)
        atTop (𝓝 (d4WordMass 0 L v)) :=
  ⟨d4FiniteFourierSeparation, d4CircleSeparation, d4DifferentNaturalWord⟩

end LambertDigits.Distribution
