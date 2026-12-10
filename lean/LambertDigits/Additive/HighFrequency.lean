import LambertDigits.Additive.NaturalCorrelation
import LambertDigits.Correlation.Natural.PlusCollision

/-! # The high plus-frequency contribution at every real scale -/
noncomputable section
open Filter Finset LambertDigits.Collision LambertDigits.Additive.Model
open scoped Topology
namespace LambertDigits.Additive

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), high frequencies vanish
uniformly throughout the complete square-root window. -/
theorem additiveHighFrequencyUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (f : ℕ → ℕ), Class f →
      ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
        ‖highPlusContributionF f X u‖ ≤ ε := by
  obtain ⟨a, C, ha, hC, hc⟩ := additivePairCorrelationUniform hAS
  have hlim : Tendsto (fun X => (LambertDigits.Collision.H X : ℝ) *
      (C * Real.exp (-a * Real.sqrt (lambda X)))) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc, mul_left_comm, mul_comm] using
      (H_mul_exp_sqrt_tendsto ha).const_mul C
  filter_upwards [hc, lambda_tendsto.eventually_gt_atTop 0,
    hlim.eventually (ge_mem_nhds hε)] with X hX hl hsmall
  intro f hf u hu huX
  refine (LambertDigits.Correlation.Natural.high_plus_general_pointwise_le
    (fun θ => additivePhase f (-θ)) (additivePhase f)
    hl (mul_nonneg hC.le (Real.exp_pos _).le) ?_).trans hsmall
  intro θ hθ b hb
  obtain ⟨hb1, hbH⟩ := mem_Icc.mp hb
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hbound : |((b : ℤ) : ℝ)| ≤ LambertDigits.Collision.H X := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      using (Nat.cast_le.mpr hbH : (b : ℝ) ≤ LambertDigits.Collision.H X)
  exact hX f hf θ hθ b hb0 hbound u hu huX

end LambertDigits.Additive

#print axioms LambertDigits.Additive.additiveHighFrequencyUniform
