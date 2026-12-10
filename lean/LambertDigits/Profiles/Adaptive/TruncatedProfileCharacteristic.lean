import LambertDigits.Profiles.Adaptive.ArithmeticProfileCharacteristic
import LambertDigits.Profiles.Adaptive.ProfileCentering

/-! # The literal finite prefix on the original arithmetic source -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Laws
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Equation bounded:limit.
The fixed finite truncation has the genuine Gaussian factor-product limit.
-/
theorem truncatedProfileCharacteristic {B r : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f) (ψ : ℕ → ℤ)
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) (hpos : ∀ i, 0 < v i)
    {g : ℝ → ℤ} (hg : Monotone g)
    (hstab : StabilizesOnConstantIntervals (fun i => centeredProfile ψ (v i)) id g)
    (t : ℝ) (hY : ∀ i, 2 ≤ shiftedScale (v i) t) :
    Tendsto (fun i =>
      (Window.sourceSample (shiftedScale (v i) t) (hY i)).complexMean
        (fun n => phaseChar (profileTruncation B f (centeredCoefficients ψ (v i)) n r)))
      atTop (𝓝 (∏ j : Fin r, gaussianFactor g (gaussianBaseAngle B j.val) t)) := by
  have h := arithmeticProfileCharacteristic hB hf ψ v hv hpos hg hstab t hY
    (fun j : Fin r => gaussianBaseAngle B j.val)
  have heq (i n : ℕ) :
      (∏ j : Fin r, integerPhase (gaussianBaseAngle B j.val)
        (ψ (f (n + (j.val + 1))) - ψ (v i))) =
      phaseChar (profileTruncation B f (centeredCoefficients ψ (v i)) n r) := by
    rw [profileCharacterProduct]
    congr 1
    simpa only [profileTruncation, centeredCoefficients, Nat.add_assoc] using
      Fin.sum_univ_eq_sum_range
        (fun j : ℕ => ((ψ (f (n + (j + 1))) - ψ (v i) : ℤ) : ℝ) /
          (B : ℝ) ^ (j + 1)) r
  simpa only [heq] using h

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.truncatedProfileCharacteristic
