import LambertDigits.Profiles.Adaptive.SharpnessWindowDerivative
import LambertDigits.Profiles.Adaptive.SharpnessEnumeration
import LambertDigits.Profiles.Adaptive.SharpnessMidpointStages
import LambertDigits.Profiles.Adaptive.SharpnessCoefficients

/-! # The full geometric part of the single actual sharpness construction -/
noncomputable section
open Real Set Filter Finset
open scoped Classical Topology ContDiff BigOperators
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
integer mass in every cell of the single repeated schedule.
-/
def sharpnessActualCellMassZ (starts : ℕ → ℕ) (n : ℕ) : ℤ :=
  ((sharpnessStageValues starts sharpnessStageAmplitude n : ℕ) : ℤ)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
midpoint radius inherited from the cell's genuine stage.
-/
def sharpnessActualRadius (starts : ℕ → ℕ) : ℕ → ℝ :=
  sharpnessStageValues starts Sharpness.midpointStageRadius

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessActualRadiusPositive (starts : ℕ → ℕ) (n : ℕ) :
    0 < sharpnessActualRadius starts n :=
  (Sharpness.midpointStageRadiusBounds (sharpnessStageIndex starts n)).1

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessActualRadiusSmall (starts : ℕ → ℕ) (n : ℕ) :
    sharpnessActualRadius starts n ≤ 1 / 4 :=
  (Sharpness.midpointStageRadiusBounds (sharpnessStageIndex starts n)).2

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
positive profile; no normality or derivative-comparison input enters its
definition.
-/
def sharpnessActualProfile (starts : ℕ → ℕ) : ℝ → ℝ :=
  sharpnessRootProfile
    (sharpnessStageValues starts (fun j => (sharpnessStageAmplitude j : ℝ)))
    (sharpnessActualRadius starts) (sharpnessActualRadiusPositive starts)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the real and
integer copies are related by an exact coefficient cast.
-/
theorem sharpnessActualMassCast (starts : ℕ → ℕ) :
    (fun n => (sharpnessActualCellMassZ starts n : ℝ)) =
      sharpnessStageValues starts (fun j => (sharpnessStageAmplitude j : ℝ)) := by
  funext n
  simp only [sharpnessActualCellMassZ, sharpnessStageValues, Int.cast_natCast]

/-- Paper: rem:profile-window-sharpness (Remark F.34), the final
profile has literally the integer coefficients used by the Weyl proof.
-/
theorem sharpnessActualCoefficients (starts : ℕ → ℕ) :
    (fun n : ℕ => ⌊sharpnessActualProfile starts (n : ℝ)⌋) =
      sharpnessCoefficients (sharpnessActualCellMassZ starts)
        (sharpnessActualRadius starts) (sharpnessActualRadiusPositive starts) := by
  funext n
  unfold sharpnessCoefficients
  rw [sharpnessActualMassCast]
  rfl

/-- Paper: rem:profile-window-sharpness (Remark F.34), all genuine
scheduled masses are positive integers.
-/
theorem sharpnessStageAmplitudePositive (k : ℕ) : 0 < sharpnessStageAmplitude k :=
  (pow_pos (by norm_num : 0 < (2 : ℕ)) (k+1)).trans_le
    (sharpnessStageAmplitudeLower k)

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessStageAmplitudeRealPositive (k : ℕ) :
    (1 / 8 : ℝ) < sharpnessStageAmplitude k := by
  have hk : (1 : ℝ) ≤ sharpnessStageAmplitude k := by
    exact_mod_cast sharpnessStageAmplitudePositive k
  linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34), the fixed
initial mass makes the future-independent majorant explicit.
-/
theorem sharpnessStageAmplitudeZero : sharpnessStageAmplitude 0 = 2 := by decide

/-- Paper: rem:profile-window-sharpness (Remark F.34), smoothness,
strict increase and positivity hold on the fixed tail [1,infinity).
-/
theorem sharpnessActualProfileSmoothIncreasing (starts : ℕ → ℕ) :
    ContDiffOn ℝ ∞ (sharpnessActualProfile starts) (Ici (1 : ℝ)) ∧
      StrictMonoOn (sharpnessActualProfile starts) (Ici (1 : ℝ)) ∧
      ∀ x : ℝ, 1 ≤ x → 0 < deriv (sharpnessActualProfile starts) x := by
  have hs : ContDiffOn ℝ ∞ (sharpnessActualProfile starts) (Ici (1 : ℝ)) :=
    (sharpnessRootProfileSmooth _ _ (sharpnessActualRadiusPositive starts)
      (fun n => by linarith [sharpnessActualRadiusSmall starts n])).mono
        (fun x hx => show (0 : ℝ) < x from lt_of_lt_of_le (by norm_num) hx)
  have hp (x : ℝ) (hx : 1 ≤ x) : 0 < deriv (sharpnessActualProfile starts) x :=
    sharpnessRootProfileDerivativePositive (sharpnessActualRadiusPositive starts)
      (fun n => by linarith [sharpnessActualRadiusSmall starts n])
      (fun n => sharpnessStageAmplitudeRealPositive (sharpnessStageIndex starts n))
      (lt_of_lt_of_le zero_lt_one hx)
  refine ⟨hs, strictMonoOn_of_deriv_pos (convex_Ici _) hs.continuousOn ?_, hp⟩
  intro x hx
  exact hp x (interior_subset hx)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
linear majorant is exactly 36 and is independent of all future choices.
-/
theorem sharpnessActualProfileLinearBound {starts : ℕ → ℕ}
    (hmass : ∀ k : ℕ, k ≠ 0 → sharpnessStageAmplitude k ≤ starts k)
    {x : ℝ} (hx : 1 ≤ x) : |sharpnessActualProfile starts x| ≤ 36 * x := by
  have hbound (n : ℕ) :
      sharpnessStageValues starts (fun j => (sharpnessStageAmplitude j : ℝ)) n ≤ n + 2 := by
    simpa only [sharpnessStageAmplitudeZero, Nat.cast_ofNat] using
      sharpnessStageMassRealBound starts sharpnessStageAmplitude hmass n
  have h := sharpnessRootProfileLinearBound (sharpnessActualRadiusPositive starts)
    (fun n => by linarith [sharpnessActualRadiusSmall starts n])
    (fun n => sharpnessStageAmplitudeRealPositive (sharpnessStageIndex starts n))
    (by norm_num : (0 : ℝ) ≤ 2) hbound hx
  norm_num at h ⊢
  exact h

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
root increments diverge on every real scale.
-/
theorem sharpnessActualProfileRootIncrements {starts : ℕ → ℕ}
    (hs : StrictMono starts) :
    Tendsto (fun x : ℝ => sharpnessActualProfile starts (x + sqrt x) -
      sharpnessActualProfile starts x) atTop atTop :=
  sharpnessRootIncrementsDiverge (sharpnessActualRadiusPositive starts)
    (sharpnessActualRadiusSmall starts)
    (fun n => sharpnessStageAmplitudeRealPositive (sharpnessStageIndex starts n))
    (sharpnessStageValuesTendsto hs sharpnessStageAmplitudeTendsto)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the four
geometric properties of the constructed profile, kept separate from the
arithmetic nonnormality assertion.
-/
structure SharpnessGeometry (W : ℝ → ℝ) (G : ℝ) (φ : ℝ → ℝ) : Prop where
  smoothIncreasingTail : ∃ N : ℕ, ContDiffOn ℝ ∞ φ (Ici (N : ℝ)) ∧
    StrictMonoOn φ (Ici (N : ℝ)) ∧ ∀ x : ℝ, (N : ℝ) ≤ x → 0 < deriv φ x
  linearGrowth : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, |φ x| ≤ C * x
  derivativeComparison : ∃ X₀ : ℝ, 0 ≤ X₀ ∧
    ∀ x x' : ℝ, X₀ ≤ x → X₀ ≤ x' → |x' - x| ≤ W x →
      G⁻¹ ≤ deriv φ x' / deriv φ x ∧ deriv φ x' / deriv φ x ≤ G
  rootIncrements : Tendsto (fun x : ℝ => φ (x + sqrt x) - φ x) atTop atTop

/-- Paper: rem:profile-window-sharpness (Remark F.34), actual
integer stage thresholds suffice for all geometric properties of the
single repeated base/factor-count construction. No normality hypothesis
is assumed or encoded as geometric progress.
-/
theorem sharpnessActualGeometryThresholds (W : ℝ → ℝ)
    (hWpos : ∀ x : ℝ, 0 < x → 0 < W x)
    (hW : Tendsto (fun x : ℝ => W x / sqrt x) atTop (𝓝 0))
    {G : ℝ} (hG : 1 < G) :
    ∃ thresholds : ℕ → ℕ, (∀ j, 4 ≤ thresholds j) ∧
      ∀ starts : ℕ → ℕ, StrictMono starts →
        (∀ k : ℕ, k ≠ 0 → sharpnessStageAmplitude k ≤ starts k) →
        (∀ j, thresholds j ≤ starts j) →
        SharpnessGeometry W G (sharpnessActualProfile starts) := by
  obtain ⟨thresholds, ht, hcomparison⟩ := sharpnessDerivativeStageThresholds W hWpos hW
    sharpnessStageAmplitude Sharpness.midpointStageRadius
    (fun k => (Sharpness.midpointStageRadiusBounds k).1)
    (fun k => by linarith [(Sharpness.midpointStageRadiusBounds k).2])
    sharpnessStageAmplitudeRealPositive hG
  refine ⟨thresholds, ht, ?_⟩
  intro starts hs hmass hthresholds
  obtain ⟨X, hX⟩ := hcomparison starts hthresholds
  refine ⟨⟨1, by simpa only [Nat.cast_one] using sharpnessActualProfileSmoothIncreasing starts⟩,
    ⟨36, by norm_num, ?_⟩, ⟨max 0 X, le_max_left _ _, ?_⟩,
    sharpnessActualProfileRootIncrements hs⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact sharpnessActualProfileLinearBound hmass hx
  · intro x x' hx hx' hd
    exact hX x x' ((le_max_right _ _).trans hx) ((le_max_right _ _).trans hx') hd

end LambertDigits.Profiles.Adaptive
