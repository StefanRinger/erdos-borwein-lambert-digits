import LambertDigits.Additive.PowerPairHigh
import LambertDigits.Additive.PowerPairLowModel

/-! # The closed ordered exponent-pair source law -/
noncomputable section
open Filter Real LambertDigits.Collision
open scoped Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
ordered exponent-pair source sum converges to one through every real
source scale. High frequencies, dependent source rests, the actual
two-site coupling and the independent Poisson model are all discharged. -/
theorem powerPairSourceCountUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      ‖powerPairSourceCount alpha (Nonlinear.exponentCap alpha X) u-1‖≤ε := by
  filter_upwards [powerPairHighUniform hAS ha ha3 (ε/3) (by positivity),
    powerPairLowModelUniform ha ha3 (ε/3) (by positivity),
    powerPairPoissonUniform ha (ε/3) (by positivity)] with X hhigh hlow hmodel
  intro u hu
  calc
    _ ≤ ‖powerPairSourceCount alpha (Nonlinear.exponentCap alpha X) u-
          powerPairLow alpha (Nonlinear.exponentCap alpha X) X u‖+
        ‖powerPairLow alpha (Nonlinear.exponentCap alpha X) X u-1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε/3+(‖powerPairLow alpha (Nonlinear.exponentCap alpha X) X u-
        powerPairPoisson alpha X u‖+‖powerPairPoisson alpha X u-1‖) :=
      add_le_add (hhigh u hu) (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ ε/3+(ε/3+ε/3) := add_le_add le_rfl (add_le_add (hlow u hu) (hmodel u hu))
    _ = ε := by ring

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerPairSourceCountUniform
