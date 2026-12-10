import LambertDigits.NumberFields.Binary.Distance.PrimeDistanceCore
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PrimeBlockInput

/-! # Closed multivalue prime distance

the finite-class proof is instantiated with the
existing closed AS prime-block estimates and their exact norm adapter.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary.Distance
namespace PhaseBounds
variable {m k : ℕ} {d : ExponentPrimeData m} (b : PhaseBounds d k)

/-- The three prime-block estimates are already closed in the protected
AS development; no analytic hypothesis remains in this theorem. -/
theorem distance_eventually (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
      (∀ n : ℕ, ‖g n‖ ≤ 1) → d.PrimeValues A X g θ →
      LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) ((k : ℝ) * θ) →
      LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))
        (b.distanceConstant * Real.sqrt (LambertDigits.Collision.lambda X)) :=
  b.distance_eventually_of_blocks LambertDigits.Correlation.Construction.primeBlockInput LambertDigits.Correlation.Construction.norm_primeTwistBlockSum A

/-- The infimum is taken over the actual nonempty family of twists. -/
theorem distance_infimum_eventually (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
      (∀ n : ℕ, ‖g n‖ ≤ 1) → d.PrimeValues A X g θ →
      LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) ((k : ℝ) * θ) →
      b.distanceConstant * Real.sqrt (LambertDigits.Collision.lambda X) ≤
        LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ)) := by
  filter_upwards [b.distance_eventually A,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX hlog
  intro g θ hg hp hgap
  apply LambertDigits.PrimeInputs.le_M (sq_nonneg X)
    (Real.one_le_rpow hlog (by norm_num : (0 : ℝ) ≤ 1 / 125))
  intro q hq hqQ χ t ht
  rw [← LambertDigits.Correlation.Natural.dist_q_eq_distance_square]
  exact hX g θ hg hp hgap q hq hqQ χ t ht

end PhaseBounds
end LambertDigits.NumberFields.Binary.Distance
