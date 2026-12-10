import LambertDigits.Distribution.FullyActive
import LambertDigits.Additive.PowerCollisionLimit

/-! # Closed original collision law for nonlinear prime-count shifts -/
noncomputable section
open Filter LambertDigits.Additive.Model
open scoped Topology
namespace LambertDigits.Distribution

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
untruncated ordered dyadic source collision density tends to one uniformly
through the complete real source window. Source:
LambertDigits.Additive.powerCollisionUniform.
-/
theorem nonlinearCollisionUniform {alpha : ℝ} (ha : 1/2<alpha) (ha3 : alpha<3)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (Real.sqrt X) X,
      |2*C_f (LambertDigits.Additive.powerOmegaShift alpha) u-1|≤ε :=
  LambertDigits.Additive.powerCollisionUniform theoremAS_fullyActive ha ha3 ε hε

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
unordered collision statistic for floor(omega(n)^alpha) has limit one half
through all real scales, without any mathematical input remaining.
Source: LambertDigits.Additive.powerCollisionTendsto.
-/
theorem nonlinearCollisionTendsto {alpha : ℝ} (ha : 1/2<alpha) (ha3 : alpha<3) :
    Tendsto (C_f (LambertDigits.Additive.powerOmegaShift alpha)) atTop (𝓝 (1/2 : ℝ)) :=
  LambertDigits.Additive.powerCollisionTendsto theoremAS_fullyActive ha ha3

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.nonlinearCollisionUniform
#print axioms LambertDigits.Distribution.nonlinearCollisionTendsto
