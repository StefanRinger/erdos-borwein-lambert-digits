import LambertDigits.Additive.PowerSourceBoundary
import LambertDigits.Additive.PowerOmegaTailRates
import LambertDigits.Additive.PowerPairCollision

/-! # The original nonlinear collision statistic at every real source scale -/
noncomputable section
open Filter Real LambertDigits.Collision LambertDigits.Additive.Model
open scoped Classical Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the literal untruncated ordered collision statistic tends uniformly to one
on every inner real source scale, with both original source errors removed. -/
theorem powerCollisionUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      |2*C_f (powerOmegaShift alpha) u-1|≤ε := by
  have ha0 : 0<alpha := by linarith
  filter_upwards [powerPairSourceCountUniform hAS ha ha3 (ε/3) (by positivity),
    powerHighExponentLossUniform ha0 (ε/3) (by positivity),
    powerPairEndpointUniform ha ha3 (ε/3) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with X hsource htail hedge hX
  intro u hu
  have hu0 : 0<u := (sqrt_pos.mpr hX).trans_le hu.1
  have hboundary := powerCollisionSourceBoundary alpha (Nonlinear.exponentCap alpha X)
    (powerSourceDisplacementCap alpha X) hu0 (powerSourceDisplacementBound ha0.le hu.2)
  have hbound : ‖((2*C_f (powerOmegaShift alpha) u : ℝ) : ℂ)-1‖≤ε := by
    calc
      _ ≤ ‖((2*C_f (powerOmegaShift alpha) u : ℝ) : ℂ)-
          powerPairSourceCount alpha (Nonlinear.exponentCap alpha X) u‖+
        ‖powerPairSourceCount alpha (Nonlinear.exponentCap alpha X) u-1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε/3+ε/3+ε/3 := add_le_add
        (hboundary.trans (add_le_add (htail u hu) (hedge u hu))) (hsource u hu)
      _ = ε := by ring
  simpa only [←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] using hbound

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual unordered original source collision density tends to one half
through all real scales. No finite exponent cutoff remains in this statement. -/
theorem powerCollisionTendsto (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) :
    Tendsto (C_f (powerOmegaShift alpha)) atTop (𝓝 (1/2 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [powerCollisionUniform hAS ha ha3 ε hε,
    eventually_ge_atTop (1 : ℝ)] with u hu hu1
  have hsmall := hu u ⟨sqrt_le_self_iff.mpr (Or.inr hu1),le_rfl⟩
  have he : |C_f (powerOmegaShift alpha) u-1/2|=
      |2*C_f (powerOmegaShift alpha) u-1|/2 := by
    rw [show C_f (powerOmegaShift alpha) u-1/2=
      (2*C_f (powerOmegaShift alpha) u-1)/2 by ring,abs_div]
    norm_num
  rw [Real.dist_eq,he]
  linarith

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerCollisionUniform
#print axioms LambertDigits.Additive.powerCollisionTendsto
