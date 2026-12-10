import LambertDigits.Profiles.Adaptive.TruncatedCounterMoment
import LambertDigits.Profiles.Adaptive.CenteredMomentScales

/-! # Uniform truncated counter moments at the actual shifted output scales -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The true concentration radius keeps the bounded-test coupling cost small.
-/
theorem scaledRadiusExponentBound {v : ℕ} {Y A ε : ℝ}
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hnu : 0 ≤ nu Y)
    (hroot : sqrt (lambda Y) / sqrt (v : ℝ) ≤ 2)
    (hbudget : 2 * A * ε ≤ 3) :
    (A / sqrt (v : ℝ)) * Window.concentrationRadius ε Y ≤ nu Y := by
  have h := mul_le_mul_of_nonneg_left hroot (mul_nonneg hA hε)
  have hcoef : A * ε * (sqrt (lambda Y) / sqrt (v : ℝ)) ≤ 3 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcoef hnu
  unfold Window.concentrationRadius
  calc
    _ = (A * ε * (sqrt (lambda Y) / sqrt (v : ℝ))) * nu Y / 3 := by ring
    _ ≤ 3 * nu Y / 3 := div_le_div_of_nonneg_right hmul (by norm_num)
    _ = _ := by ring

namespace Window
open LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The actual source's truncated counter moments are uniformly bounded on
all coordinates; the source and coupling are supplied internally.
-/
theorem truncatedCounterMomentEventually {B : ℕ} (hB : 2 ≤ B)
    {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) (A t ε : ℝ)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hbudget : 2 * A * ε ≤ 3) :
    ∀ᶠ i : ℕ in atTop, ∃ hY : 2 ≤ shiftedScale (v i) t,
      ∀ j : Offset (offsets B (shiftedScale (v i) t)),
        (sourceSample (shiftedScale (v i) t) hY).mean (fun n =>
          truncatedCenteredExponential (mu (shiftedScale (v i) t))
            (A / sqrt (v i : ℝ)) (concentrationRadius ε (shiftedScale (v i) t))
            (count (offsets B (shiftedScale (v i) t)) (primeWindow (shiftedScale (v i) t)) n j)) ≤
              2 * exp (A ^ 2 + 1) + 1 := by
  have hYtop := shiftedScaleTendsto hv t
  have hqsmall := (shiftedSmallExponentTendsto hv A).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hpoisson := (shiftedPoissonExponentTendsto hv A t).eventually
    (ge_mem_nhds (show A ^ 2 < A ^ 2 + 1 by linarith))
  have hroot := (shiftedRootRatioTendsto hv t).eventually
    (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hYtop.eventually (couplingEventually hB), hYtop.eventually_ge_atTop 2,
    hYtop.eventually (LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 2),
    hYtop.eventually (LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 0),
    hqsmall, hpoisson, hroot] with i hC hY hlam hnu hqsmall hpoisson hroot
  obtain ⟨C⟩ := hC
  refine ⟨hY, fun j => ?_⟩
  have hq : 0 ≤ A / sqrt (v i : ℝ) := div_nonneg hA (sqrt_nonneg _)
  have hlampos : 0 < lambda (shiftedScale (v i) t) := by linarith
  have hroot' : sqrt (lambda (shiftedScale (v i) t)) / sqrt (v i : ℝ) ≤ 2 := by
    simpa only [shiftedScaleLambda] using hroot
  have hradius := scaledRadiusExponentBound hA hε hnu hroot' hbudget
  have hexp : exp ((A / sqrt (v i : ℝ)) * concentrationRadius ε (shiftedScale (v i) t)) ≤
      lambda (shiftedScale (v i) t) := by
    apply (exp_le_exp.mpr hradius).trans_eq
    exact exp_log hlampos
  have herror : 4 * exp ((A / sqrt (v i : ℝ)) * concentrationRadius ε (shiftedScale (v i) t)) /
      lambda (shiftedScale (v i) t) ^ 4 ≤ 1 := by
    calc
      _ ≤ 4 * lambda (shiftedScale (v i) t) / lambda (shiftedScale (v i) t) ^ 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity)
      _ = 4 / lambda (shiftedScale (v i) t) ^ 3 := by field_simp [hlampos.ne']
      _ ≤ 1 := by
        apply (div_le_one (pow_pos hlampos 3)).mpr
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlam 3
        norm_num at hpow
        linarith
  have htest := truncatedCounterExponentialBound hY C j hq hqsmall
    (concentrationRadius ε (shiftedScale (v i) t))
  exact htest.trans (add_le_add
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hpoisson) (by norm_num)) herror)

end Window
end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.scaledRadiusExponentBound
#print axioms LambertDigits.Profiles.Adaptive.Window.truncatedCounterMomentEventually
