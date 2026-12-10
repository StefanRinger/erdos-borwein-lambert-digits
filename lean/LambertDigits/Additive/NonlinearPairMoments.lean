import LambertDigits.Additive.NonlinearPairInstantiation
import LambertDigits.Additive.NonlinearPairRates

/-! # Closed actual upper pair moments for nonlinear prime-count shifts -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Classical Topology
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
actual nonlinear field has the original source-derived pair majorant,
uniformly over all complete couplings and all large real scales. -/
theorem fieldPairMajorantEventually {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3)
    {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2) :
    ∀ᶠ Y : ℝ in atTop,∀K : Couplings alpha Y,
      (field alpha η Y K).Ptwo≤(incidenceCount alpha η Y : ℝ)*pairMajorant alpha η Y := by
  filter_upwards [fieldPairLeSourcesEventually alpha η,
    sourcePairMeanEventually ha ha3 hη hηhalf] with Y hfield hsource K
  exact (hfield K).trans ((add_le_add hsource le_rfl).trans_eq (by
    unfold pairMajorant pairCouplingError
    ring))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
cell normalization preserves the fully proved original pair upper bound. -/
theorem fieldNormalizedPairMajorantEventually {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3)
    {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2) :
    ∀ᶠ Y : ℝ in atTop,∀K : Couplings alpha Y,
      (field alpha η Y K).Ptwo/cellCount alpha η Y≤pairMajorant alpha η Y*
        ((incidenceCount alpha η Y : ℝ)/cellCount alpha η Y) := by
  filter_upwards [fieldPairMajorantEventually ha ha3 hη hηhalf] with Y h K
  exact (div_le_div_of_nonneg_right (h K) (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the positive
excess of the true normalized field pair moment vanishes through every real
scale. The actual source law, endpoint losses and coupling errors are all discharged. -/
theorem fieldPairExcessEventually (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop,∀K : Couplings alpha Y,
      max 0 ((field alpha η Y K).Ptwo/cellCount alpha η Y-1)≤ε := by
  filter_upwards [fieldNormalizedPairMajorantEventually (by linarith) ha3 hη hηhalf,
    (normalizedPairMajorantTendsto hAS ha ha3 hη hηhalf).eventually
      (ge_mem_nhds (by linarith : (1 : ℝ)<1+ε))] with Y hpair hupper K
  exact max_le hε.le (by linarith [hpair K])

end LambertDigits.Additive.Nonlinear

#print axioms LambertDigits.Additive.Nonlinear.fieldPairExcessEventually
