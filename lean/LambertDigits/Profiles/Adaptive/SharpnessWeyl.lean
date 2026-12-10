import LambertDigits.Profiles.Adaptive.SharpnessReference

/-! # Genuine exceptional dyadic Weyl windows for the sharpness reference

The already closed positive-limit theorem of Proposition supplies
frequency one directly. No converse Weyl theorem or new halving argument is
needed to obtain the exact exceptional windows consumed by Remark.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Laws

/-- Paper: rem:profile-window-sharpness (Remark F.34), the genuine dyadic
reference windows. Frequency one works, and the lower bound is fixed while
the scale exceeds every prescribed real threshold.
-/
theorem sharpnessReferenceExceptionalScales {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} (hB : 2 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X₀ : ℝ, ∃ Y : ℝ, ∃ hY : 2 ≤ Y,
      X₀ ≤ Y ∧ ε ≤ ‖(Window.sourceSample Y hY).complexMean
        (fun n => phaseChar ((B : ℝ) ^ n * profileSeries B f sharpnessReference))‖ := by
  obtain ⟨N, G, s, hK, hs⟩ := sharpnessReferenceData
  obtain ⟨d⟩ := hK.preparedBoundedProfileData
    (sharpnessReferenceMonotone.monotoneOn (Set.Ici N)) hs
  let L : ℝ := ∏' j : ℕ,
    ‖gaussianFactor d.profile (gaussianBaseAngle B j) d.shift‖
  have hL : 0 < L := (d.gaussianProducts B hB).2
  have hlim : Tendsto (fun i =>
      ‖(Window.sourceSample (shiftedScale (d.centers i) d.shift) (d.scaleLarge i)).complexMean
        (fun n => phaseChar ((B : ℝ) ^ n * profileSeries B f sharpnessReference))‖)
      atTop (𝓝 L) := by
    apply (boundedSpreadPositiveLimit hB hf hK d).congr'
    apply Eventually.of_forall
    intro i
    have hc := centeredOrbitMeanNorm
      (Window.sourceSample (shiftedScale (d.centers i) d.shift) (d.scaleLarge i))
      (fun n => n) hf hK hB (d.centers i) (1 : ℤ)
    simp_rw [profileOrbitPhase hf hK hB] at hc
    simpa only [Int.cast_one, one_mul] using hc
  refine ⟨L / 2, half_pos hL, ?_⟩
  intro X₀
  have hlower : ∀ᶠ i : ℕ in atTop,
      L / 2 < ‖(Window.sourceSample (shiftedScale (d.centers i) d.shift)
        (d.scaleLarge i)).complexMean
        (fun n => phaseChar ((B : ℝ) ^ n * profileSeries B f sharpnessReference))‖ :=
    hlim.eventually (lt_mem_nhds (by linarith : L / 2 < L))
  have hlarge := (shiftedScaleTendsto d.centersTendsto d.shift).eventually_ge_atTop X₀
  obtain ⟨i, hi, hnorm⟩ := (hlarge.and hlower).exists
  exact ⟨_, d.scaleLarge i, hi, hnorm.le⟩

/-- Paper: rem:profile-window-sharpness (Remark F.34), the stated
nonzero-frequency form of the exceptional-reference assertion.
-/
theorem sharpnessReferenceWeylException {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} (hB : 2 ≤ B) :
    ∃ q : ℤ, q ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ X₀ : ℝ, ∃ Y : ℝ, ∃ hY : 2 ≤ Y,
        X₀ ≤ Y ∧ ε ≤ ‖(Window.sourceSample Y hY).complexMean
          (fun n => phaseChar ((q : ℝ) *
            ((B : ℝ) ^ n * profileSeries B f sharpnessReference)))‖ := by
  obtain ⟨ε, hε, hscales⟩ := sharpnessReferenceExceptionalScales hf hB
  refine ⟨1, by norm_num, ε, hε, ?_⟩
  simpa only [Int.cast_one, one_mul] using hscales

end LambertDigits.Profiles.Adaptive
