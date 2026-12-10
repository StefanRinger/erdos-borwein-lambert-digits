import LambertDigits.Normality.Divergence.Exponential.ActualData
import LambertDigits.Normality.Divergence.Exponential.AtomClosure
import LambertDigits.Normality.Divergence.Exponential.ScoreClosure

/-! The actual arithmetic entropy input is closed from the very same
finite remainder, full Poisson law and literal selected cards. -/
noncomputable section
open Filter Finset
open LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence
namespace Exponential

/-- Paper: thm:I (Theorem 5.1), positive-index transport of the actual
    finite signed truncation, leaving the unused value at zero unrestricted. -/
theorem signedTruncatedSeriesTail_congr_positive {f g : ℕ → ℤ}
    (h : ∀ n : ℕ, 0 < n → f n = g n) (B m J : ℕ) :
    signedTruncatedSeriesTail f B m J = signedTruncatedSeriesTail g B m J := by
  unfold signedTruncatedSeriesTail
  apply sum_congr rfl
  intro j hj
  rw [h (m+j) (by have := (mem_Icc.mp hj).1; omega)]

/-- Paper: thm:I (Theorem 5.1), positive-index transport of the actual
    arithmetic-progression truncated word deficit. -/
theorem truncatedDeficit_congr_positive {f g : ℕ → ℤ}
    (h : ∀ n : ℕ, 0 < n → f n = g n) {B : ℕ} (hB : 0 < B)
    (L J D N Q : ℕ) :
    averageAPSignedTruncatedCeilingDeficit hB f L J D N Q =
      averageAPSignedTruncatedCeilingDeficit hB g L J D N Q := by
  have hw : truncatedSignedCeilingWord hB f L J D =
      truncatedSignedCeilingWord hB g L J D := by
    funext n e
    unfold truncatedSignedCeilingWord
    rw [signedTruncatedSeriesTail_congr_positive h]
  unfold averageAPSignedTruncatedCeilingDeficit
  rw [hw]

/-- Paper: thm:I (Theorem 5.1), full actual signed truncation entropy
    on every scale for the divergence class, with no atom, coverage,
    remainder, tail or model assumption. -/
theorem coefficient_truncation_deficit_tendsto_zero {a B : ℕ}
    (d : MStarDataDiv a) (hB : 2 ≤ B) (htype : HasFiniteType (logRatio a B)) :
    Tendsto (fun Y : ℕ => averageAPSignedTruncatedCeilingDeficit (by omega : 0 < B)
      d.coeff (d.wordLengthNat Y) (d.truncationLengthNat B Y)
      (d.dilationNat Y) (d.activeSampleSizeNat Y) (d.modulusNat Y)) atTop (𝓝 0) := by
  obtain ⟨κ, c₀, hk, hc₀, happrox⟩ := htype
  let angle := logRatio a B
  let theta := ActiveParameters.atomTheta d κ
    (paperAtomConstant angle κ (paperReserveConstant angle))
  let pivot := actualPaperSelection d B theta angle (ActiveParameters.vbar d)
    (ActiveParameters.L0 d) (ActiveParameters.atomK d κ)
    (ActiveParameters.reserveThreshold d angle)
  let C := paperData d B theta pivot
  have hk0 : 0 < κ := by linarith
  have hangle : 0 < angle := logRatio_pos d.two_le_a hB
  have hconst := paperAtomConstant_pos (κ := κ) hangle (paperReserveConstant_pos hangle)
  have htheta := ActiveParameters.atomTheta_between_zero_one_eventually d hk0 hconst
  obtain ⟨hcoeff, hmodel, hrest, hframe⟩ := paperData_actual_inputs d hB theta pivot htheta
  have hatom : C.LocalAtoms (by omega : 0 < B) :=
    localAtoms_selectedPaperData d hB κ c₀ hk hc₀ happrox
  have hcover : C.CardCoverage B := cardCoverage_selectedPaperData d hB κ hk0
  have hparam : C.PaperParameters B := paperData_parameters d B theta pivot
  have hh := C.actual_truncation_deficit_tendsto_zero hB hcoeff hmodel hrest hatom hcover hframe
  simpa only [hparam.L_eq, hparam.J_eq, hparam.D_eq, hparam.Q_eq,
    C.scale_eq_actual hparam] using hh

end Exponential

/-- Paper: thm:I (Theorem 5.1), the arithmetic
    entropy bound, including arbitrary positive-index representatives. -/
theorem actualTruncationEntropyInput : ActualTruncationEntropyInput := by
  intro a B d hB g hg htype
  have h := Exponential.coefficient_truncation_deficit_tendsto_zero d hB htype
  simpa only [Exponential.truncatedDeficit_congr_positive hg] using h

#print axioms Exponential.coefficient_truncation_deficit_tendsto_zero
#print axioms actualTruncationEntropyInput
end LambertDigits.Normality.Divergence
