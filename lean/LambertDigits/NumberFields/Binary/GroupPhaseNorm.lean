import LambertDigits.NumberFields.Binary.GroupMoments
import LambertDigits.NumberFields.Binary.Distance.PolynomialGeometry
import LambertDigits.PrimeInputs.PrimePhases

/-! # The finite-group polynomial norm bounds

All bounds concern the actual exponent distribution.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary
namespace BinaryActionData
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable [Nonempty X] [MulAction.IsPretransitive G X]
variable (d : BinaryActionData G X)

/-- The corrected Burnside margin controls the norm on the whole circle. -/
theorem phasePolynomial_sine_lower (hX : 2 ≤ Fintype.card X) (θ : ℝ) :
    (d.exponentDistribution 0 / 2) * |Real.sin (2 * Real.pi * θ)| ≤
      ‖d.phasePolynomial θ‖ := by
  have hm := (d.sine_margin hX).2
  rw [← Distance.sineBalance_eq_filtered] at hm
  exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans
    (Distance.sineBalance_mul_abs_sin_le_phaseNorm d.exponentDistribution
      d.exponentDistribution_nonneg θ)

/-- Every zero is an actual half-integer frequency. -/
theorem phasePolynomial_eq_zero_implies_half_integer (hX : 2 ≤ Fintype.card X)
    (θ : ℝ) (hzero : d.phasePolynomial θ = 0) : ∃ k : ℤ, 2 * θ = k := by
  have h := d.phasePolynomial_sine_lower hX θ
  rw [hzero, norm_zero] at h
  have hc := (d.sine_margin hX).1
  have hs : Real.sin (2 * Real.pi * θ) = 0 := by
    apply abs_eq_zero.mp
    nlinarith [abs_nonneg (Real.sin (2 * Real.pi * θ))]
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  refine ⟨k, ?_⟩
  apply (mul_right_inj' Real.pi_ne_zero).mp
  nlinarith

/-- Nonzero parity mean gives a strictly positive uniform polynomial norm. -/
theorem phasePolynomial_uniform_lower (hX : 2 ≤ Fintype.card X)
    (hparity : d.parityMean ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, c ≤ ‖d.phasePolynomial θ‖ := by
  have hb : 0 < Distance.sineBalance d.exponentDistribution := by
    rw [Distance.sineBalance_eq_filtered]
    exact (d.sine_margin hX).1.trans_le (d.sine_margin hX).2
  obtain ⟨c, hc, hbound⟩ := Distance.exists_uniform_polynomial_lower
    d.exponentDistribution d.exponentDistribution_nonneg hb
    (by rw [d.distribution_total]; norm_num) hparity
  refine ⟨c, hc, fun θ => ?_⟩
  simpa only [Distance.exponentPolynomial_ePhase, phasePolynomial] using hbound (LambertDigits.Collision.ePhase θ)
    (LambertDigits.Collision.norm_ePhase θ)

/-- The literal half-integer exclusion supplies the sine factor. -/
theorem two_mul_gap_le_abs_sin {δ θ : ℝ} (hδ : 0 ≤ δ)
    (hgap : LambertDigits.Collision.distanceOfIntegers δ (2 * θ)) :
    2 * δ ≤ |Real.sin (2 * Real.pi * θ)| := by
  have hc := LambertDigits.PrimeInputs.phase_cos_lower hδ hgap
  have hcos : Real.cos (2 * Real.pi * (2 * θ)) =
      1 - 2 * Real.sin (2 * Real.pi * θ) ^ 2 := by
    convert Real.cos_two_mul_eq_one_sub (2 * Real.pi * θ) using 1 <;> congr 1 <;> ring
  rw [hcos] at hc
  have hs := sq_abs (Real.sin (2 * Real.pi * θ))
  nlinarith [abs_nonneg (Real.sin (2 * Real.pi * θ))]

/-- The square-root scale distance proof uses this linear norm lower bound. -/
theorem phasePolynomial_half_gap_lower (hX : 2 ≤ Fintype.card X)
    {δ θ : ℝ} (hδ : 0 ≤ δ)
    (hgap : LambertDigits.Collision.distanceOfIntegers δ (2 * θ)) :
    d.exponentDistribution 0 * δ ≤ ‖d.phasePolynomial θ‖ := by
  have hs := two_mul_gap_le_abs_sin hδ hgap
  have hc := d.exponentDistribution_nonneg 0
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ d.exponentDistribution 0 / 2)
  have hp := d.phasePolynomial_sine_lower hX θ
  nlinarith

end BinaryActionData
end LambertDigits.NumberFields.Binary
