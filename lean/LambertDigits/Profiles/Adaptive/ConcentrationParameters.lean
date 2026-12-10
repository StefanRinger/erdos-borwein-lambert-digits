import LambertDigits.Profiles.Adaptive.WindowMertens
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The tighter common concentration scale of the final paper

The radius is epsilon sqrt(lambda) log(lambda)/3. In particular this file
does not reuse the original lambda^(2/3) concentration width.
-/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu lambda_tendsto nu_tendsto)

/-- Paper: lem:window (Lemma F.31(c)), one third of the literal new width.
-/
def concentrationRadius (ε Y : ℝ) : ℝ := ε * sqrt (lambda Y) * nu Y / 3

/-- Paper: lem:window (Lemma F.31(c)), the scale separation needed for the Poisson tail.
-/
theorem logOverRootTendsto :
    Tendsto (fun Y => nu Y / sqrt (lambda Y)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  simpa only [Real.sqrt_eq_rpow, Function.comp_def, nu] using h.comp lambda_tendsto

/-- Paper: lem:window (Lemma F.31(c)), the new radius is compatible with
the actual Poisson mean, its displacement, and a fixed additive remainder.
-/
theorem concentrationRadiusData {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      0 < mu Y ∧ 0 < concentrationRadius ε Y ∧ concentrationRadius ε Y ≤ mu Y ∧
      |mu Y - lambda Y| ≤ concentrationRadius ε Y ∧ mu Y ≤ lambda Y ∧
      9 ≤ concentrationRadius ε Y := by
  have hroot : Tendsto (fun Y => ε * sqrt (lambda Y)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp lambda_tendsto).const_mul_atTop hε
  have hratio := logOverRootTendsto.eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (ε + 1))))
  filter_upwards [muDeviationEventually, lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1, hroot.eventually_ge_atTop 60, hratio]
      with Y hmu hlam hnu hlarge hratio
  have hlam0 : 0 < lambda Y := by linarith
  have hsqrt : 0 < sqrt (lambda Y) := sqrt_pos.2 hlam0
  have hsquare : sqrt (lambda Y) ^ 2 = lambda Y := sq_sqrt hlam0.le
  have hratio' : nu Y * (2 * (ε + 1)) ≤ sqrt (lambda Y) := by
    have h := (div_le_div_iff₀ hsqrt (by positivity : 0 < 2 * (ε + 1))).mp hratio
    simpa only [one_mul] using h
  have hprod := mul_le_mul_of_nonneg_right hratio' hsqrt.le
  have hν0 : 0 ≤ nu Y := by linarith
  have hrad : 0 < concentrationRadius ε Y := by unfold concentrationRadius; positivity
  have hradUpper : concentrationRadius ε Y ≤ lambda Y / 2 := by
    unfold concentrationRadius
    nlinarith [mul_nonneg hsqrt.le hν0]
  have hlarge' := mul_le_mul_of_nonneg_right hlarge hν0
  have habs : |mu Y - lambda Y| = lambda Y - mu Y := by
    rw [abs_sub_comm, abs_of_nonneg hmu.1]
  refine ⟨by linarith [hmu.2.2], hrad, hradUpper.trans hmu.2.2, ?_, ?_, ?_⟩
  · rw [habs]
    unfold concentrationRadius
    nlinarith [hmu.2.1]
  · linarith [hmu.1]
  · unfold concentrationRadius
    nlinarith

/-- Paper: lem:window (Lemma F.31(c)), a logarithmic-square Poisson
exponent absorbs the whole O(lambda) set of coordinates.
-/
theorem poissonUnionRateTendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Y => lambda Y * exp (-a * nu Y ^ 2)) atTop (𝓝 0) := by
  have hz : Tendsto (fun Y => exp (-nu Y)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp nu_tendsto
  apply squeeze_zero' _ _ hz
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with Y hlam
    exact mul_nonneg hlam (exp_pos _).le
  · filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
      nu_tendsto.eventually_ge_atTop 0, nu_tendsto.eventually_ge_atTop (2 / a)]
        with Y hlam hnu hlarge
    have haν : 2 ≤ a * nu Y := by
      have h := (div_le_iff₀ ha).mp hlarge
      nlinarith
    have hbound := mul_le_mul_of_nonneg_right haν hnu
    have heq : lambda Y = exp (nu Y) := by
      exact (exp_log hlam).symm
    conv_lhs => arg 1; rw [heq]
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith

/-- Paper: lem:window (Lemma F.31(c)), the exponential arithmetic
remainder tail also absorbs every O(lambda) family of coordinates.
-/
theorem remainderUnionRateTendsto (A : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun Y => lambda Y * exp (A * nu Y - b * sqrt (lambda Y) * nu Y))
      atTop (𝓝 0) := by
  have hz : Tendsto (fun Y => exp (-nu Y)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp nu_tendsto
  have hroot : Tendsto (fun Y => b * sqrt (lambda Y)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp lambda_tendsto).const_mul_atTop hb
  apply squeeze_zero' _ _ hz
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with Y hlam
    exact mul_nonneg hlam (exp_pos _).le
  · filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
      nu_tendsto.eventually_ge_atTop 0, hroot.eventually_ge_atTop (A + 2)]
        with Y hlam hnu hlarge
    have hbound := mul_le_mul_of_nonneg_right hlarge hnu
    have heq : lambda Y = exp (nu Y) := (exp_log hlam).symm
    conv_lhs => arg 1; rw [heq]
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith

end LambertDigits.Profiles.Adaptive.Window
#print axioms LambertDigits.Profiles.Adaptive.Window.logOverRootTendsto
#print axioms LambertDigits.Profiles.Adaptive.Window.concentrationRadiusData
#print axioms LambertDigits.Profiles.Adaptive.Window.poissonUnionRateTendsto
#print axioms LambertDigits.Profiles.Adaptive.Window.remainderUnionRateTendsto
