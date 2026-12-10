import LambertDigits.Foundations.Analytic.RealFrameOrders

/-! Literal the corresponding statement scale orders on real Y, without rounding the sample N.
-/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Distribution

/-- Paper: par:orders, all orders on the true active real scale.
Source declaration: LambertDigits.Foundations.Analytic.realActiveFrameOrders.
-/
theorem activeFrameOrders {a B : ℕ} (d : MStarDataDiv a) (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) :
    LambertDigits.Foundations.Analytic.RealFrameOrders d.activeScale d.activeNu d.activeDilation d.activeSampleSize
      d.activeWordLength (fun Y => ⌈4 * d.activeScale Y / (η * log (B : ℝ))⌉₊)
      d.activeWindowMass := LambertDigits.Foundations.Analytic.realActiveFrameOrders d hB hη

/-- Paper: par:orders, all orders on the true additive real scale.
Source declaration: LambertDigits.Foundations.Analytic.realAdditiveFrameOrders.
-/
theorem additiveFrameOrders {B : ℕ} (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η) :
    LambertDigits.Foundations.Analytic.RealFrameOrders LambertDigits.Arithmetic.Model.PaperParameter.lambda LambertDigits.Arithmetic.Model.PaperParameter.nu
      LambertDigits.Arithmetic.Model.PaperParameter.D LambertDigits.Arithmetic.Model.PaperParameter.N LambertDigits.Arithmetic.Model.PaperParameter.ell
      (fun Y => ⌈4 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / (η * log (B : ℝ))⌉₊)
      LambertDigits.Foundations.Entropy.ExampleParameters.mu := LambertDigits.Foundations.Analytic.realAdditiveFrameOrders hB hη

end LambertDigits.Distribution
