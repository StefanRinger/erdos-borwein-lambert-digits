import LambertDigits.Applications.Extensions.D4AveragedFourier
import LambertDigits.Applications.Extensions.D4AlternatingTail
import LambertDigits.Applications.Extensions.D4FullMoment
import LambertDigits.Applications.Extensions.D4ParityBias
import LambertDigits.Applications.Extensions.D4Numerics

/-! Closed final numerical assembly with the actual quantitative tail. -/
noncomputable section
open scoped Classical BigOperators
namespace LambertDigits.Applications.Extensions

/-- Paper: eq:d4-finite-separation (Equation D.2), the literal
finite quotient form at R=20 for the complete original circle laws. -/
def d4FiniteSeparation : ℝ :=
  (∑ k ∈ Finset.range (2 ^ 20), (-1 : ℝ) ^ k *
    Real.log (‖d4Fourier 0 k‖ / ‖d4Fourier 1 k‖)) / (2 : ℝ) ^ 20

/-- Paper: eq:d4-finite-separation (Equation D.2), logarithm of
the quotient equals the difference of the two actual finite means;
the proved nonzero Fourier coefficients justify both logarithms. -/
theorem d4FiniteSeparationEq :
    d4FiniteSeparation = d4AlternatingLogMean 0 20 - d4AlternatingLogMean 1 20 := by
  unfold d4FiniteSeparation d4AlternatingLogMean
  simp_rw [Real.log_div (norm_ne_zero_iff.mpr (d4FourierNonzero 0 _))
    (norm_ne_zero_iff.mpr (d4FourierNonzero 1 _)), mul_sub]
  rw [Finset.sum_sub_distrib, sub_div]

/-- Paper: eq:d4-finite-separation (Equation D.2), the complete
R=20 Fourier separation with all original arithmetic and tail inputs
proved and discharged. -/
theorem d4FourierSeparation : (1 / 5 : ℝ) < d4FiniteSeparation := by
  rw [d4FiniteSeparationEq]
  have htail := d4AlternatingFourierTailOfMoment d4FullMarkMomentBound
  apply d4AlternatingSeparationOfBounds
    (π0 := d4ParityMass 0) (π1 := d4ParityMass 1) (M := d4MarkMoment)
  · simpa only [neg_div] using d4ParityMassDifferenceLe
  · exact d4FullMarkMomentBound.2.1
  · exact d4FullMarkMomentBound.2.2
  · simpa [d4AlternatingLogMean, d4ParityMass, d4MarkMoment] using
      htail 0 20 (by norm_num)
  · simpa [d4AlternatingLogMean, d4ParityMass, d4MarkMoment] using
      htail 1 20 (by norm_num)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), at least one
actual Fourier coefficient distinguishes the two complete laws. -/
theorem d4FourierWitness : ∃ k : ℤ, d4Fourier 0 k ≠ d4Fourier 1 k := by
  by_contra h
  push_neg at h
  have hmean : d4AlternatingLogMean 0 20 = d4AlternatingLogMean 1 20 := by
    simp only [d4AlternatingLogMean, h]
  have hsep := d4FourierSeparation
  rw [d4FiniteSeparationEq, hmean, sub_self] at hsep
  norm_num at hsep

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the two complete
circle laws differ after every carry has been included. -/
theorem d4CircleLawsDifferent : d4Circle 0 ≠ d4Circle 1 := by
  obtain ⟨k, hk⟩ := d4FourierWitness
  intro heq
  apply hk
  simp only [d4Fourier, heq]

end LambertDigits.Applications.Extensions
