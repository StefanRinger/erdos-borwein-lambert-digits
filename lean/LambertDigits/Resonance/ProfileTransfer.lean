import LambertDigits.Resonance.ProfileTail
import LambertDigits.Normality.Divergence.CommonTail
import LambertDigits.Normality.Divergence.TailEvent
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Framework

/-! # Reduction to actual finite-word deficits on the active scale -/

noncomputable section
open Filter
open scoped Classical Topology BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Digits.Foundation.BinaryObstruction

variable {a B : ℕ}

/-- Increasing the growth parameter permits a longer truncation, with the same envelope. -/
def withBound (d : MStarDataDiv a) (K : ℝ) : MStarDataDiv a :=
  { d with
    K := max d.K K
    two_le_K := d.two_le_K.trans (le_max_left _ _)
    G_growth := by
      intro p hp hS v
      exact (d.G_growth p hp hS v).trans
        (pow_le_pow_left₀ (by linarith [d.two_le_K]) (le_max_left _ _) _)
    H_growth := by
      intro p hp v
      exact (d.H_growth p hp v).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [d.two_le_K]) (le_max_left _ _) _)
          (by linarith [d.one_le_C p hp])) }

/-- Only the active primes and the growth parameter of the majorant affect this limit. -/
def WordDeficit (d : MStarDataDiv a) (hB : 2 ≤ B) (u : ℕ → ℤ) : Prop :=
  Tendsto (fun Y : ℕ => averageAPSignedTruncatedCeilingDeficit (by omega : 0 < B)
    u (d.wordLengthNat Y) (d.truncationLengthNat B Y)
    (d.dilationNat Y) (d.activeSampleSizeNat Y) (d.modulusNat Y)) atTop (𝓝 0)

theorem normal_of_wordDeficit (d : MStarDataDiv a) (hB : 2 ≤ B) {u : ℕ → ℤ}
    (hdom : ∀ n : ℕ, 2 ≤ n → |(u n : ℝ)| ≤ (d.coeff n : ℝ))
    (hword : WordDeficit d hB u) : IsNormal B (seriesValue B u) := by
  rw [LambertDigits.Resonance.Geometry.Converse.seriesValue_eq_integerCoefficientSeries]
  apply isNormal_of_averageAP_signedTruncatedSeries_entropy hB u
    (summable_of_envelope d hB hdom)
    d.dilationNat d.wordLengthNat (d.truncationLengthNat B) d.modulusNat
    (E := actualCommonTailEvent d B d.coeff)
  · exact Eventually.of_forall d.dilationNat_pos
  · exact Eventually.of_forall d.modulusNat_pos
  · exact d.wordLengthNat_tendsto
  · exact d.wordLengthNat_div_scale_tendsto_zero
  · exact d.modulusNat_div_sampleSize_tendsto_zero
  · filter_upwards [d.wordLengthNat_tendsto.eventually_ge_atTop 1] with Y hY
    intro r _ n _ hgood e
    have hJ : 1 ≤ d.truncationLengthNat B Y := hY.trans (Nat.le_add_right _ _)
    exact (farTail_le_envelope d hB hdom (ceilIndex e n) _ hJ).trans_lt
      (actualCommonTailEvent_good d B d.coeff Y r n hgood e)
  · exact activeCommonTailInput d hB d.coeff (fun _ _ => rfl)
  · exact hword

theorem HasEnvelope.normal_of_limits {P : Set ℕ} {u : ℕ → ℤ}
    (hu : HasEnvelope P u) (hB : 2 ≤ B) (K : ℝ)
    (hlimit : ∀ {b : ℕ} (e : MStarDataDiv b), e.P₀ = P → K ≤ e.K → WordDeficit e hB u) :
    IsNormal B (seriesValue B u) := by
  obtain ⟨b, e, hP, he⟩ := hu
  exact normal_of_wordDeficit (withBound e K) hB he
    (hlimit (withBound e K) hP (le_max_right _ _))

end LambertDigits.Resonance.Lattice
