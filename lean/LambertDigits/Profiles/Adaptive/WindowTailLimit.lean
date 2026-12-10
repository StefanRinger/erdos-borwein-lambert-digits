import LambertDigits.Profiles.Adaptive.WindowTail
import LambertDigits.Profiles.Adaptive.WindowTailBounds

/-! # The complete common-window tail limit -/

noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators

namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: lem:window (Lemma F.31(d)), the near mean is absorbed by the
literal five-lambda geometric reserve.
-/
theorem nearTailReserveBound {C : ℝ} (hC : 0 ≤ C)
    {B : ℕ} (hB : 2 ≤ B) {Y : ℝ} (hY : 10 ≤ Y) :
    ((10 * C * factorCountMeanConstant) * (log (10 * Y)) ^ 2) /
        (B : ℝ) ^ length B Y ≤
      (40 * C * factorCountMeanConstant) * exp (-3 * lambda Y) := by
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  have hcoef : 0 ≤ 10 * C * factorCountMeanConstant := by
    have := factorCountMeanConstantPos.le
    positivity
  have hlogY : log Y = exp (lambda Y) := (Real.exp_log (log_pos hY1)).symm
  have hlogup : log (10 * Y) ≤ 2 * log Y := by
    rw [log_mul (by norm_num : (10 : ℝ) ≠ 0) hY0.ne']
    have hh := log_le_log (by norm_num : (0 : ℝ) < 10) hY
    linarith
  have hlog0 : 0 ≤ log (10 * Y) := log_nonneg (by linarith)
  have hlogsq : log (10 * Y) ^ 2 ≤ 4 * (log Y) ^ 2 := by
    have hh := pow_le_pow_left₀ hlog0 hlogup 2
    nlinarith
  have hpower : (log Y) ^ 2 * exp (-5 * lambda Y) = exp (-3 * lambda Y) := by
    rw [hlogY, pow_two, ← exp_add, ← exp_add]
    congr 1
    ring
  calc
    _ = (10 * C * factorCountMeanConstant) *
        (log (10 * Y) ^ 2 * (1 / (B : ℝ) ^ length B Y)) := by ring
    _ ≤ (10 * C * factorCountMeanConstant) *
        (4 * (log Y) ^ 2 * exp (-5 * lambda Y)) := by
      apply mul_le_mul_of_nonneg_left _ hcoef
      exact mul_le_mul hlogsq (cutoffWeightBound hB Y) (by positivity) (by positivity)
    _ = (40 * C * factorCountMeanConstant) *
        ((log Y) ^ 2 * exp (-5 * lambda Y)) := by ring
    _ = _ := by rw [hpower]

/-- Paper: lem:window (Lemma F.31(d)), the actual mean of the infinite signed
tail tends to zero through every sufficiently large real scale.
-/
theorem profileTailWindowLimit {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y : ℝ => profileTailMean B f ψ Y (length B Y)) atTop (𝓝 0) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hnear : Tendsto (fun Y =>
      (40 * C * factorCountMeanConstant) * exp (-3 * lambda Y)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3))).const_mul
          (40 * C * factorCountMeanConstant)
  have hfloor : Tendsto (fun Y : ℝ => ⌊2 * Y⌋₊) atTop atTop := by
    simpa only [Function.comp_def, id_eq] using
      (tendsto_nat_floor_atTop (α := ℝ)).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hfar : Tendsto (fun Y : ℝ =>
      LambertDigits.Normality.Divergence.fractionalForwardError (B : ℝ) 1 C ⌊2 * Y⌋₊) atTop (𝓝 0) :=
    (LambertDigits.Normality.Divergence.fractionalForwardError_tendsto_zero hB1
      (by norm_num : (0 : ℝ) < 1) C).comp hfloor
  have hlimit := hnear.add hfar
  simp only [add_zero] at hlimit
  apply squeeze_zero' _ _ hlimit
  · exact Eventually.of_forall fun Y =>
      div_nonneg (sum_nonneg (fun m _ => abs_nonneg _)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (10 : ℝ)] with Y hY
    exact (profileTailMeanBound hf hC hψ hB (by linarith : 2 ≤ Y) (length B Y)).trans
      (add_le_add (nearTailReserveBound hC hB hY) le_rfl)

/-- Paper: lem:window (Lemma F.31(d)), both assertions together, with the
band-maximum assertion retained in its stronger uniform form.
-/
theorem windowTailAndBandDecay {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y : ℝ => profileTailMean B f ψ Y (length B Y)) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ,
      |(h : ℝ) - lambda Y| ≤ (lambda Y) ^ (2 / 3 : ℝ) →
        (1 / (B : ℝ) ^ length B Y) * |(ψ h : ℝ)| < ε) :=
  ⟨profileTailWindowLimit hf hC hψ hB, profileBandValuesUniformSmall hC hψ hB⟩

end LambertDigits.Profiles.Adaptive.Window

#print axioms LambertDigits.Profiles.Adaptive.Window.nearTailReserveBound
#print axioms LambertDigits.Profiles.Adaptive.Window.profileTailWindowLimit
#print axioms LambertDigits.Profiles.Adaptive.Window.windowTailAndBandDecay
