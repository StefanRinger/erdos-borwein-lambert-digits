import LambertDigits.Profiles.Adaptive.WindowTailLimit

/-! # A future-independent tail envelope for the diagonal sharpness construction

This exposes the explicit majorant already proved in the the corresponding statement(d) calculation.
Its threshold is independent of every future choice of coefficient profile.
-/

noncomputable section
open Real Filter
open scoped Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34), using Lemma(d).
The genuine uniform tail envelope depends only on the base and the fixed
global coefficient bound.
-/
def uniformProfileTailEnvelope (B : ℕ) (C Y : ℝ) : ℝ :=
  (40 * C * factorCountMeanConstant) * exp (-3 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y) +
    LambertDigits.Normality.Divergence.fractionalForwardError (B : ℝ) 1 C ⌊2 * Y⌋₊

/-- Paper: rem:profile-window-sharpness (Remark F.34), using Lemma(d).
The same actual envelope bounds every coefficient sequence at once.
-/
theorem uniformProfileTailBound {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h, |(ψ h : ℝ)| ≤ C * (2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) {Y : ℝ} (hY : 10 ≤ Y) :
    Window.profileTailMean B f ψ Y (Window.length B Y) ≤
      uniformProfileTailEnvelope B C Y := by
  exact (Window.profileTailMeanBound hf hC hψ hB (by linarith : 2 ≤ Y)
    (Window.length B Y)).trans
      (add_le_add (Window.nearTailReserveBound hC hB hY) le_rfl)

/-- Paper: rem:profile-window-sharpness (Remark F.34), using Lemma(d).
The future-independent envelope tends to zero on every real scale.
-/
theorem uniformProfileTailEnvelopeTendsto {B : ℕ} (hB : 2 ≤ B) (C : ℝ) :
    Tendsto (uniformProfileTailEnvelope B C) atTop (𝓝 0) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hnear : Tendsto (fun Y : ℝ =>
      (40 * C * factorCountMeanConstant) * exp (-3 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3))).const_mul
          (40 * C * factorCountMeanConstant)
  have hfloor : Tendsto (fun Y : ℝ => ⌊2 * Y⌋₊) atTop atTop := by
    simpa only [Function.comp_def, id_eq] using
      (tendsto_nat_floor_atTop (α := ℝ)).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hfar := (LambertDigits.Normality.Divergence.fractionalForwardError_tendsto_zero hB1
    (by norm_num : (0 : ℝ) < 1) C).comp hfloor
  change Tendsto (fun Y : ℝ => uniformProfileTailEnvelope B C Y) atTop (𝓝 0)
  simpa only [uniformProfileTailEnvelope, Function.comp_def, zero_add] using hnear.add hfar

/-- Paper: rem:profile-window-sharpness (Remark F.34). The exceptional
reference scale may be chosen before any future stages, because this threshold
is uniform in both factor counters and every later admissible profile.
-/
theorem uniformProfileTailEventually {B : ℕ} (hB : 2 ≤ B) {C : ℝ} (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ f : ℕ → ℕ, IsFactorCount f → ∀ ψ : ℕ → ℤ,
      (∀ h, |(ψ h : ℝ)| ≤ C * (2 : ℝ)^h) →
      Window.profileTailMean B f ψ Y (Window.length B Y) ≤ ε := by
  filter_upwards [eventually_ge_atTop (10 : ℝ),
    (uniformProfileTailEnvelopeTendsto hB C).eventually_lt_const hε] with Y hY hsmall
  intro f hf ψ hψ
  exact (uniformProfileTailBound hf hC hψ hB hY).trans hsmall.le

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.uniformProfileTailBound
#print axioms LambertDigits.Profiles.Adaptive.uniformProfileTailEventually
