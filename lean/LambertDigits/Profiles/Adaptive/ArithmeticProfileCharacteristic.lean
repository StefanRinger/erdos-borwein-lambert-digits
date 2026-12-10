import LambertDigits.Profiles.Adaptive.ArithmeticGaussian
import LambertDigits.Profiles.Adaptive.ProfileCharacteristic
import LambertDigits.Profiles.Adaptive.CenteredProfileReadback
import LambertDigits.Profiles.Adaptive.ShiftedScales
import LambertDigits.Digits.Laws.Phases

/-! # The finite profile character on the original arithmetic source

The center is the actual bounded-spread integer v and the full joint
arithmetic Gaussian law is proved by the common-window coupling.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false
open LambertDigits.Digits.Laws

/-- Paper: prop:bounded (Proposition F.33), Steps 2 and 4.
The actual arithmetic profile character has the complete finite Gaussian
product limit; every coordinate belongs to the same original sample.
-/
theorem arithmeticProfileCharacteristic {B r : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f) (ψ : ℕ → ℤ)
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) (hpos : ∀ i, 0 < v i)
    {g : ℝ → ℤ} (hg : Monotone g)
    (hstab : StabilizesOnConstantIntervals (fun i => centeredProfile ψ (v i)) id g)
    (t : ℝ) (hY : ∀ i, 2 ≤ shiftedScale (v i) t) (θ : Fin r → ℝ) :
    Tendsto (fun i =>
      (Window.sourceSample (shiftedScale (v i) t) (hY i)).complexMean
        (fun n => ∏ j : Fin r,
          integerPhase (θ j) (ψ (f (n + (j.val + 1))) - ψ (v i)))) atTop
      (𝓝 (∏ j : Fin r, gaussianFactor g (θ j) t)) := by
  have hcenter : Tendsto (fun i =>
      (Window.mu (shiftedScale (v i) t) -
        LambertDigits.Arithmetic.Model.PaperParameter.lambda (shiftedScale (v i) t)) / sqrt (v i : ℝ))
      atTop (𝓝 0) := by
    simpa only [shiftedScaleLambda] using shiftedMuCenterErrorTendsto hv t
  have hGauss := arithmeticGaussian (r := r) hB hf
    (fun i => shiftedScale (v i) t) (fun i => (v i : ℝ)) t hY
    (fun i => by exact_mod_cast hpos i) (shiftedScaleTendsto hv t)
    (tendsto_natCast_atTop_atTop.comp hv) (shiftedMuDivCenterTendsto hv t)
    (Eventually.of_forall fun i => shiftedScaleLambda (v i) t) hcenter
    (shiftedNuSquaredDivCenterTendsto hv t)
  have hchar := changingProfilesCharacteristicLimit
    (fun i => centeredProfileMeasurable ψ (v i)) hg hstab
    (fun i => Window.sourceMeasure (shiftedScale (v i) t) (hY i))
    (fun i (n : ℕ) (j : Fin r) =>
      ((f (n + (j.val + 1)) : ℝ) - (v i : ℝ)) / sqrt (v i : ℝ))
    t hGauss θ
  have hread (i n : ℕ) (j : Fin r) :
      centeredProfile ψ (v i)
        (((f (n + (j.val + 1)) : ℝ) - (v i : ℝ)) / sqrt (v i : ℝ)) =
      ψ (f (n + (j.val + 1))) - ψ (v i) :=
    centeredProfileAtCounter ψ (v i) _ (hpos i)
  simpa only [id_eq, hread, Window.sourceMeasureIntegral] using hchar

/-- Paper: prop:bounded (Proposition F.33), Equation bounded:limit.
The base angle uses the original positive offset j+1.
-/
theorem integerPhaseBaseAngle (B j : ℕ) (z : ℤ) :
    integerPhase (gaussianBaseAngle B j) z =
      phaseChar ((z : ℝ) / (B : ℝ) ^ (j + 1)) := by
  have he : (2 * Real.pi / (B : ℝ) ^ (j + 1)) * (z : ℝ) =
      2 * Real.pi * ((z : ℝ) / (B : ℝ) ^ (j + 1)) := by ring
  simp only [integerPhase, gaussianBaseAngle, phaseChar, he]

/-- Paper: prop:bounded (Proposition F.33), Equation bounded:limit.
The product of finite integer characters is the literal truncated phase.
-/
theorem profileCharacterProduct {r : ℕ} (B : ℕ) (u : Fin r → ℤ) :
    (∏ j : Fin r, integerPhase (gaussianBaseAngle B j.val) (u j)) =
      phaseChar (∑ j : Fin r, (u j : ℝ) / (B : ℝ) ^ (j.val + 1)) := by
  rw [phaseChar_sum]
  exact Finset.prod_congr rfl fun j _ => integerPhaseBaseAngle B j.val (u j)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.arithmeticProfileCharacteristic
#print axioms LambertDigits.Profiles.Adaptive.integerPhaseBaseAngle
#print axioms LambertDigits.Profiles.Adaptive.profileCharacterProduct
