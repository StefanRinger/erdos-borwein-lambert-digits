import LambertDigits.Additive.NonlinearIntensity
import LambertDigits.Additive.NonlinearWindowPoisson
import LambertDigits.Additive.NonlinearPairMoments

/-! # Closed joint Poisson windows for the actual nonlinear model -/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
all true first and pair moments are discharged: the actual nonlinear
model has the joint Pois(1) product characteristic law on every fixed
consecutive R-window, with one threshold for every Fourier vector and
every original complete coupling. -/
theorem fieldJointWindowsEventually (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha η : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) (hη : 0<η) (hηhalf : η≤1/2)
    (R : ℕ) (hR : 0<R) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop,∀ K : Couplings alpha Y,
      ∀ theta : Fin R → ℝ,windowPoissonError alpha η Y K R theta≤ε :=
  fieldWindowPoissonUniformOfMoments ha ha3 hη hηhalf
    (fieldIntensityEventually (by linarith) ha3 hη hηhalf)
    (fieldPairExcessEventually hAS ha ha3 hη hηhalf) R hR ε hε

end LambertDigits.Additive.Nonlinear
#print axioms LambertDigits.Additive.Nonlinear.fieldJointWindowsEventually
