import LambertDigits.Collision.KernelDecay
import LambertDigits.Collision.KernelGrid

/-!
# Absolute moments of the actual low-frequency kernel

The kernel may have either sign (and is represented as complex-valued).
The quadratic moment therefore uses its norm, exactly as in the fixed-gap
proof. The existing Schwartz decay and lattice envelope bounds are reused.
-/

noncomputable section
open scoped BigOperators

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Collision

/-- Paper: app:proof-single-gap (Appendix C.2), absolute summability
of the actual integer kernel samples. -/
theorem kernelIntegerNormSummable {L : ℝ} (hL : 0 < L) :
    Summable (fun j : ℤ => ‖kernel L (j : ℝ)‖) := by
  obtain ⟨C, hC, hdecay⟩ := kernel_polynomial_decay 2
  have hpoint (j : ℤ) : ‖kernel L (j : ℝ)‖ ≤ (C / L) * gridProfile L j := by
    simpa only [gridProfile, inverseSquareProfile, div_eq_mul_inv, one_mul]
      using hdecay L hL (j : ℝ)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
    ((gridProfile_int_summable hL).mul_left (C / L))

/-- Paper: app:proof-single-gap (Appendix C.2), the fourth order
Schwartz bound controls the quadratic kernel weight by the same envelope. -/
theorem kernelQuadraticEnvelope :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ x : ℝ,
      x ^ 2 * ‖kernel L x‖ ≤ (C * L) * gridProfile L x := by
  obtain ⟨C, hC, hdecay⟩ := kernel_polynomial_decay 4
  refine ⟨C, hC, ?_⟩
  intro L hL x
  have hq : 0 < 1 + |x| / L := by positivity
  have habs : |x| ≤ L * (1 + |x| / L) := by
    have he : L * (1 + |x| / L) = L + |x| := by field_simp <;> ring
    rw [he]
    linarith
  have hsq : x ^ 2 ≤ L ^ 2 * (1 + |x| / L) ^ 2 := by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg x) habs 2
  calc
    x ^ 2 * ‖kernel L x‖ ≤
        x ^ 2 * ((C / L) / (1 + |x| / L) ^ 4) :=
      mul_le_mul_of_nonneg_left (hdecay L hL x) (sq_nonneg x)
    _ ≤ (L ^ 2 * (1 + |x| / L) ^ 2) *
        ((C / L) / (1 + |x| / L) ^ 4) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = (C * L) * gridProfile L x := by
      unfold gridProfile inverseSquareProfile
      field_simp <;> ring

/-- Paper: app:proof-single-gap (Appendix C.2), the absolute second
kernel moment is summable and O(L²), with one constant for all L ≥ 1. -/
theorem kernelQuadraticMomentBound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      Summable (fun j : ℤ => (j : ℝ) ^ 2 * ‖kernel L (j : ℝ)‖) ∧
        (∑' j : ℤ, (j : ℝ) ^ 2 * ‖kernel L (j : ℝ)‖) ≤ C * L ^ 2 := by
  obtain ⟨C, hC, hpoint⟩ := kernelQuadraticEnvelope
  refine ⟨3 * C, by positivity, ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith
  have hd := (gridProfile_int_summable hLp).mul_left (C * L)
  have hs : Summable (fun j : ℤ => (j : ℝ) ^ 2 * ‖kernel L (j : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (fun j => hpoint L hLp j) hd
  refine ⟨hs, ?_⟩
  calc
    (∑' j : ℤ, (j : ℝ) ^ 2 * ‖kernel L (j : ℝ)‖) ≤
        ∑' j : ℤ, (C * L) * gridProfile L j :=
      hs.tsum_le_tsum (fun j => hpoint L hLp j) hd
    _ = (C * L) * ∑' j : ℤ, gridProfile L j := tsum_mul_left
    _ ≤ (C * L) * (1 + 2 * L) :=
      mul_le_mul_of_nonneg_left (gridProfile_int_tsum_le hLp) (by positivity)
    _ ≤ (C * L) * (3 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (3 * C) * L ^ 2 := by ring

end LambertDigits.Pairs.FixedGap
