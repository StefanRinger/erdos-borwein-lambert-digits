
import LambertDigits.Applications.Extensions.QuadraticInterfaces
import LambertDigits.NumberFields.Quadratic.ChiFourSeries
import LambertDigits.Applications.Extensions.ParitySeries
import LambertDigits.Applications.Extensions.ReciprocalConvergence

/-! # The two literal negative-sign reciprocal series identities

Both infinite parity splits are justified by the proved summability of the
positive and negative kernels. The coefficient series are the actual series
from the manuscript, with the first positive index retained.
-/

noncomputable section

namespace LambertDigits.NumberFields.Quadratic
open LambertDigits.Pisot.Transfer

theorem tsum_minusKernel_double {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ+, (1 : ℝ) /
      (β ^ ((doublePNat n : ℕ+) : ℕ) -
        (β ^ ((doublePNat n : ℕ+) : ℕ))⁻¹)) =
      LambertDigits.Pisot.Geometry.betaSeries (β ^ 2) oddDivisorSum := by
  change (∑' n : ℕ+, (1 : ℝ) / (β ^ (2 * (n : ℕ)) -
    (β ^ (2 * (n : ℕ)))⁻¹)) = _
  simp only [pow_mul]
  exact tsum_minusKernel_eq_oddDivisorSum (one_lt_pow₀ hβ (by decide : 2 ≠ 0))

theorem tsum_plusKernel_double {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ+, (1 : ℝ) /
      (β ^ ((doublePNat n : ℕ+) : ℕ) +
        (β ^ ((doublePNat n : ℕ+) : ℕ))⁻¹)) =
      LambertDigits.Pisot.Geometry.betaSeries (β ^ 2) h := by
  change (∑' n : ℕ+, (1 : ℝ) / (β ^ (2 * (n : ℕ)) +
    (β ^ (2 * (n : ℕ)))⁻¹)) = _
  simp only [pow_mul]
  exact tsum_plusKernel_eq_h (one_lt_pow₀ hβ (by decide : 2 ≠ 0))

/-- The first displayed negative-sign identity in subsection 10.5. -/
theorem quadraticUSeries_negative_identity {k : ℤ} (hk : 1 ≤ k) :
    (Real.sqrt (quadraticDiscriminant k (-1)))⁻¹ * quadraticUSeries k (-1) =
      LambertDigits.Pisot.Geometry.betaSeries (quadraticBeta k (-1) ^ 2) oddDivisorSum +
        LambertDigits.Pisot.Geometry.betaSeries (quadraticBeta k (-1)) hOdd := by
  have hp : QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
  have hβ := one_lt_quadraticBeta hp
  have hγ : Real.sqrt (quadraticDiscriminant k (-1)) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    have := five_le_quadraticDiscriminant hp
    linarith
  have hsum : quadraticUSeries k (-1) =
      Real.sqrt (quadraticDiscriminant k (-1)) *
        (LambertDigits.Pisot.Geometry.betaSeries (quadraticBeta k (-1) ^ 2) oddDivisorSum +
          LambertDigits.Pisot.Geometry.betaSeries (quadraticBeta k (-1)) h -
          LambertDigits.Pisot.Geometry.betaSeries (quadraticBeta k (-1) ^ 2) h) := by
    unfold quadraticUSeries
    simp_rw [quadraticU_reciprocal_negative hk]
    rw [tsum_mul_left, tsum_parity_piecewise
      (summable_minusKernel hβ) (summable_plusKernel hβ)]
    rw [tsum_minusKernel_double hβ, tsum_plusKernel_eq_h hβ,
      tsum_plusKernel_double hβ]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul, betaSeries_hOdd hβ]
  ring

/-- The second displayed negative-sign identity in subsection 10.5. -/
theorem quadraticVSeries_negative_identity {k : ℤ} (hk : 1 ≤ k) :
    quadraticVSeries k (-1) =
      LambertDigits.Pisot.Geometry.betaSeries (quadraticBeta k (-1)) oddTau +
        LambertDigits.Pisot.Geometry.betaSeries (quadraticBeta k (-1)) hEven := by
  have hp : QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
  have hβ := one_lt_quadraticBeta hp
  unfold quadraticVSeries
  simp_rw [quadraticV_reciprocal_negative hk]
  rw [tsum_parity_piecewise (summable_plusKernel hβ) (summable_minusKernel hβ),
    tsum_plusKernel_double hβ, tsum_minusKernel_eq_oddDivisorSum hβ,
    tsum_minusKernel_double hβ, betaSeries_oddTau_eq_difference hβ,
    betaSeries_hEven]
  ring

/-- The paper's two series obligations are proved, with no literature input. -/
theorem negative_series_identities : NegativeSeriesIdentities :=
  ⟨fun _ hk => quadraticUSeries_negative_identity hk,
    fun _ hk => quadraticVSeries_negative_identity hk⟩

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.quadraticUSeries_negative_identity
#print axioms LambertDigits.NumberFields.Quadratic.quadraticVSeries_negative_identity
#print axioms LambertDigits.NumberFields.Quadratic.negative_series_identities
