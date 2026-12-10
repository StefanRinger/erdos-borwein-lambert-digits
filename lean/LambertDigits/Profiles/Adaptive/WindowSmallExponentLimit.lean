import LambertDigits.Profiles.Adaptive.WindowSmallExponent
import LambertDigits.Profiles.Adaptive.CenteredMomentScales

/-! # Uniform actual remainder moments at the shifted real output scales -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The interpolated remainder exponent tends to zero at the actual shifted scales.
-/
theorem shiftedRemainderExponentTendsto {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (A t : ℝ) :
    Tendsto (fun i => 3 * (A / sqrt (v i : ℝ)) +
      (log 10 + (21 * nu (shiftedScale (v i) t) / 2 + 9)) *
        ((2 * (A / sqrt (v i : ℝ))) / log (3 / 2 : ℝ))) atTop (𝓝 0) := by
  have h1 := (shiftedSmallExponentTendsto hv A).const_mul
    (3 + 2 * (log 10 + 9) / log (3 / 2 : ℝ))
  have h2 := (shiftedNuSmallExponentTendsto hv A t).const_mul (21 / log (3 / 2 : ℝ))
  have h := h1.add h2
  simp only [mul_zero, add_zero] at h
  convert! h using 1
  funext i
  ring

namespace Window
open LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: prop:bounded (Proposition F.33), Step 3.
All actual shifted remainders have a uniform small exponential moment.
No independence from the omitted primes, excess, or model is assumed.
-/
theorem remainderSmallExponentialMomentEventually {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (A t : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ i : ℕ in atTop, ∃ hY : 2 ≤ shiftedScale (v i) t,
      ∀ j : Offset (offsets B (shiftedScale (v i) t)),
        (sourceSample (shiftedScale (v i) t) hY).mean
          (fun n => exp ((A / sqrt (v i : ℝ)) *
            (remainder f B (shiftedScale (v i) t) n j : ℝ))) ≤ exp 1 := by
  have hYtop := shiftedScaleTendsto hv t
  have hb : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)
  have hsmall := (shiftedSmallExponentTendsto hv A).eventually
    (ge_mem_nhds (show (0 : ℝ) < log (3 / 2 : ℝ) / 2 by positivity))
  have hexp := (shiftedRemainderExponentTendsto hv A t).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hYtop.eventually remainderScalesEventually,
    hYtop.eventually (lengthLeScaleEventually hB), hYtop.eventually_ge_atTop 2,
    hsmall, hexp] with i hscale hK hY hsmall hexp
  refine ⟨hY, fun j => ?_⟩
  have hq : 0 ≤ A / sqrt (v i : ℝ) := div_nonneg hA (sqrt_nonneg _)
  have hqsmall : 2 * (A / sqrt (v i : ℝ)) ≤ log (3 / 2 : ℝ) := by linarith
  have hbase := remainderSmallExponentialMomentFinite hY hK hf hscale.2.2.1 j hq hqsmall
  have hcoef : 0 ≤ (2 * (A / sqrt (v i : ℝ))) / log (3 / 2 : ℝ) := by positivity
  have hD : log 10 + (omittedPrimeMass (shiftedScale (v i) t) / 2 + 9) ≤
      log 10 + (21 * nu (shiftedScale (v i) t) / 2 + 9) := by linarith [hscale.2.2.2.2]
  apply hbase.trans
  rw [← exp_add]
  apply exp_le_exp.mpr
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hD hcoef)).trans hexp

end Window
end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.shiftedRemainderExponentTendsto
#print axioms LambertDigits.Profiles.Adaptive.Window.remainderSmallExponentialMomentEventually
