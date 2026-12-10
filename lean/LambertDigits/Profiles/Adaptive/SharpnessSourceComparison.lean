import LambertDigits.Profiles.Adaptive.SharpnessStageEvents
import LambertDigits.Profiles.Adaptive.SharpnessScaleParameters
import LambertDigits.Profiles.Adaptive.SharpnessOrbitShift

/-! # The actual source comparison with no dependence on future stage choices -/

noncomputable section
open Real Set Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages LambertDigits.Digits.Laws

/-- Paper: rem:profile-window-sharpness (Remark F.34). The explicit
future-independent tail envelope is an expectation on the original source.
-/
theorem uniformProfileTailSampleBound {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h, |(ψ h : ℝ)| ≤ C * (2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) {Y : ℝ} (hY : 10 ≤ Y) :
    (Window.sourceSample Y (by linarith)).mean
      (fun n => |Window.profileTail B f ψ n (Window.length B Y)|) ≤
        uniformProfileTailEnvelope B C Y := by
  have h := uniformProfileTailBound hf hC hψ hB hY
  rw [Window.profileTailMean, Window.sourceAverageEqSample (by linarith : 2 ≤ Y)] at h
  exact h

/-- Paper: rem:profile-window-sharpness (Remark F.34). On the original
arithmetic sample the fully constructed series differs from the exceptional
reference by the actual stage-event cost, uniform tails and a finite orbit shift.
-/
theorem sharpnessSourceComparison (E : ℕ → Prop)
    (A : ℕ → ℤ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (hA : ∀ n, 1 ≤ A n)
    {C : ℝ} (hC : 0 ≤ C) (hglobal : ∀ n, (A n : ℝ) ≤ n + C)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {B : ℕ} (hB : 2 ≤ B)
    {Y : ℝ} (hY : 10 ≤ Y) {l r k q : ℕ} {radius : ℝ}
    (hstage : ∀ i, l ≤ i → i < r → A i = (B : ℤ)^k)
    (hradius : ∀ i, l ≤ i → i < r → δ i = radius)
    (hqK : q ≤ Window.length B Y)
    (hsource : ∀ n ∈ Window.source Y, E n → ∀ j, 1 ≤ j → j ≤ Window.length B Y →
      (l : ℝ) ≤ 4 * sqrt (f (n+j) : ℝ) ∧ 4 * sqrt (f (n+j) : ℝ) < r) :
    |‖(Window.sourceSample Y (by linarith)).complexMean
        (fun n => phaseChar ((B : ℝ)^n * profileSeries B f (sharpnessCoefficients A δ hδ)))‖ -
      ‖(Window.sourceSample Y (by linarith)).complexMean
        (fun n => phaseChar ((B : ℝ)^n * profileSeries B f sharpnessReference))‖| ≤
      2*(1 - sampleEvent (Window.sourceSample Y (by linarith)) E +
        sampleEvent (Window.sourceSample Y (by linarith)) (fun n => ∃ j : Fin q,
          Sharpness.nearInteger (1/2) radius (4*sqrt (f (n+(j.val+1)) : ℝ)))) +
      2*Real.pi*((B : ℝ)^k/(B : ℝ)^q +
        uniformProfileTailEnvelope B (26+5*C) Y +
        (B : ℝ)^k * uniformProfileTailEnvelope B sharpnessReferenceGrowth Y +
        |(sharpnessStageCenter A l ((B : ℤ)^k) : ℝ)|/(B : ℝ)^(Window.length B Y)) +
      2*k/((Window.source Y).card : ℝ) := by
  have hY2 : 2 ≤ Y := by linarith
  let S := Window.sourceSample Y hY2
  have ha : (1 : ℤ) ≤ (B : ℤ)^k := one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
  have hcomp := sharpnessStageComparison S E A δ hδ hsmall hA hC hglobal ha
    hstage hradius hf hB hqK hsource
  have hpow : |(((B : ℤ)^k : ℤ) : ℝ)| = (B : ℝ)^k := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity)]
  rw [hpow] at hcomp
  have hψ := sharpnessCoefficientsExponentialBound A δ hδ hsmall hA hC hglobal
  have hψtail := uniformProfileTailSampleBound hf (by positivity : 0 ≤ 26+5*C) hψ hB hY
  have hptail := uniformProfileTailSampleBound hf sharpnessReferenceGrowthSpec.1.le
    sharpnessReferenceGrowthSpec.2 hB hY
  have hgood := sharpnessGoodEventLoss S f E radius q
  have hweighted := mul_le_mul_of_nonneg_left hptail
    (show 0 ≤ (B : ℝ)^k by positivity)
  have hcomp' :
      |‖S.complexMean (fun n => phaseChar (profileOrbit B f (sharpnessCoefficients A δ hδ) n))‖ -
        ‖S.complexMean (fun n => phaseChar ((B : ℝ)^k*profileOrbit B f sharpnessReference n))‖| ≤
      2*(1-sampleEvent S E + sampleEvent S (fun n => ∃j : Fin q,
        Sharpness.nearInteger (1/2) radius (4*sqrt (f (n+(j.val+1)) : ℝ)))) +
      2*Real.pi*((B : ℝ)^k/(B : ℝ)^q +
        uniformProfileTailEnvelope B (26+5*C) Y +
        (B : ℝ)^k*uniformProfileTailEnvelope B sharpnessReferenceGrowth Y +
        |(sharpnessStageCenter A l ((B : ℤ)^k) : ℝ)|/(B : ℝ)^(Window.length B Y)) := by
    simp only [Int.cast_pow, Int.cast_natCast] at hcomp
    have hpi : 0 ≤ 2*Real.pi := by positivity
    nlinarith
  have horbit (n : ℕ) :
      phaseChar (profileOrbit B f (sharpnessCoefficients A δ hδ) n) =
        phaseChar ((B : ℝ)^n*profileSeries B f (sharpnessCoefficients A δ hδ)) := by
    simpa only [Int.cast_one, one_mul] using
      profileOrbitPhaseOfGrowth hf (by positivity : 0 ≤ 26+5*C) hψ hB 1 n
  simp_rw [horbit] at hcomp'
  have hshift := sharpnessReferenceOrbitNormShiftLe hf hB hY2 k
  exact (abs_sub_le _ _ _).trans (add_le_add hcomp' hshift)

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessSourceComparison
