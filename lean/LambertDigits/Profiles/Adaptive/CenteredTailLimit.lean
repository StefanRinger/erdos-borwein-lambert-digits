import LambertDigits.Profiles.Adaptive.ProfileCentering
import LambertDigits.Profiles.Adaptive.ShiftedScales

/-! # The actual far centered tail at shifted real scales -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The deterministic center has the same exponential tail reserve as the
whole profile band. It is the original integer center v.
-/
theorem shiftedCenterWeightTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B)
    {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) (t : ℝ) :
    Tendsto (fun i => |(ψ (v i) : ℝ)| /
      (B : ℝ) ^ Window.length B (shiftedScale (v i) t)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hψ⟩ := hK.exponentialGrowth
  have hlim : Tendsto (fun i => C * exp (-3 * shiftedLambda (v i) t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((shiftedLambdaTendsto hv t).const_mul_atTop
          (by norm_num : (0 : ℝ) < 3))).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun i => by positivity) _ hlim
  filter_upwards [hv.eventually_ge_atTop 1,
    (shiftedLambdaDivCenterTendsto hv t).eventually
      (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with i hvi hhalf
  have hvR : (0 : ℝ) < v i := by exact_mod_cast (show 0 < v i by omega)
  have hvup : (v i : ℝ) ≤ 2 * shiftedLambda (v i) t := by
    have h := (le_div_iff₀ hvR).mp hhalf
    linarith
  have htwo : (2 : ℝ) ^ v i ≤ exp (2 * shiftedLambda (v i) t) := by
    rw [← rpow_natCast, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply exp_le_exp.mpr
    have hlog : log (2 : ℝ) ≤ 1 := by
      have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    have hm := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (v i) : (0 : ℝ) ≤ v i)
    linarith
  have hp := (hψ (v i)).trans (mul_le_mul_of_nonneg_left htwo hC.le)
  have hw := Window.cutoffWeightBound hB (shiftedScale (v i) t)
  rw [shiftedScaleLambda] at hw
  calc
    _ = (1 / (B : ℝ) ^ Window.length B (shiftedScale (v i) t)) * |(ψ (v i) : ℝ)| := by ring
    _ ≤ exp (-5 * shiftedLambda (v i) t) * (C * exp (2 * shiftedLambda (v i) t)) :=
      mul_le_mul hw hp (abs_nonneg _) (exp_pos _).le
    _ = C * exp (-3 * shiftedLambda (v i) t) := by
      rw [show exp (-5 * shiftedLambda (v i) t) * (C * exp (2 * shiftedLambda (v i) t)) =
        C * (exp (-5 * shiftedLambda (v i) t) * exp (2 * shiftedLambda (v i) t)) by ring,
        ← exp_add]
      congr 2
      ring

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The full actual expected absolute centered tail after K tends to zero.
-/
theorem centeredFarTailTendsto {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B)
    {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) (t : ℝ)
    (hY : ∀ i, 2 ≤ shiftedScale (v i) t) :
    Tendsto (fun i =>
      (Window.sourceSample (shiftedScale (v i) t) (hY i)).mean (fun n =>
        |Window.profileTail B f (centeredCoefficients ψ (v i)) n
          (Window.length B (shiftedScale (v i) t))|)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hψ⟩ := hK.exponentialGrowth
  have hraw := (Window.profileTailWindowLimit hf hC.le hψ hB).comp (shiftedScaleTendsto hv t)
  have hraw' : Tendsto (fun i =>
      (Window.sourceSample (shiftedScale (v i) t) (hY i)).mean (fun n =>
        |Window.profileTail B f ψ n (Window.length B (shiftedScale (v i) t))|))
      atTop (𝓝 0) := by
    apply hraw.congr'
    exact Eventually.of_forall fun i => Window.sourceAverageEqSample (hY i) _
  have hcenter := shiftedCenterWeightTendsto hK hB hv t
  have hlim := hraw'.add hcenter
  simp only [add_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun i =>
    (Window.sourceSample _ (hY i)).mean_nonneg _ (fun _ _ => abs_nonneg _)) _ hlim
  exact Eventually.of_forall fun i => centeredTailMeanBound
    (Window.sourceSample _ (hY i)) id hf hK hB (v i)
      (Window.length B (shiftedScale (v i) t))

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.shiftedCenterWeightTendsto
#print axioms LambertDigits.Profiles.Adaptive.centeredFarTailTendsto
