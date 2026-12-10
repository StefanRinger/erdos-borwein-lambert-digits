import LambertDigits.Profiles.Adaptive.SharpnessWeyl

/-! # Exact finite orbit shifts on the sharpness source -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Laws

/-- Paper: rem:profile-window-sharpness (Remark F.34), translating the
actual uniformly weighted source costs only its two endpoint pieces.
-/
theorem sourceComplexMeanShiftLe {Y : ℝ} (hY : 2 ≤ Y)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (k : ℕ) :
    ‖(Window.sourceSample Y hY).complexMean (fun n => a (n + k)) -
      (Window.sourceSample Y hY).complexMean a‖ ≤
      2 * k / ((Window.source Y).card : ℝ) := by
  rw [sourceComplexMeanEq, sourceComplexMeanEq, ← sub_div, norm_div]
  have hc : ‖((Window.source Y).card : ℂ)‖ = ((Window.source Y).card : ℝ) := by simp
  rw [hc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact LambertDigits.Poisson.Hits.norm_sum_Ioc_shift_sub_le a ha _ _ k
    (Nat.floor_mono (by linarith))

/-- Paper: rem:profile-window-sharpness (Remark F.34), multiplication by
a base power shifts the literal scalar orbit modulo integers.
-/
theorem profileOrbitPowerShift {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c G : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c G s) {B : ℕ} (hB : 2 ≤ B) (k n : ℕ) :
    phaseChar ((B : ℝ)^k * profileOrbit B f ψ n) =
      phaseChar ((B : ℝ)^(n+k) * profileSeries B f ψ) := by
  have h := profileOrbitPhase hf hK hB ((B : ℤ)^k) n
  simp only [Int.cast_pow, Int.cast_natCast] at h
  rw [h]
  congr 1
  rw [pow_add]
  ring

/-- Paper: rem:profile-window-sharpness (Remark F.34), the precise
reference-orbit boundary cost after multiplying the coefficients by B^k.
-/
theorem sharpnessReferenceOrbitShiftLe {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} (hB : 2 ≤ B) {Y : ℝ} (hY : 2 ≤ Y) (k : ℕ) :
    ‖(Window.sourceSample Y hY).complexMean
        (fun n => phaseChar ((B : ℝ)^k * profileOrbit B f sharpnessReference n)) -
      (Window.sourceSample Y hY).complexMean
        (fun n => phaseChar ((B : ℝ)^n * profileSeries B f sharpnessReference))‖ ≤
      2 * k / ((Window.source Y).card : ℝ) := by
  obtain ⟨N, G, s, hK, _⟩ := sharpnessReferenceData
  simp_rw [profileOrbitPowerShift hf hK hB]
  exact sourceComplexMeanShiftLe hY
    (fun n => phaseChar ((B : ℝ)^n * profileSeries B f sharpnessReference))
    (fun n => (norm_phaseChar _).le) k

/-- Paper: rem:profile-window-sharpness (Remark F.34), the corresponding
modulus bound preserves the fixed exceptional-reference lower bound.
-/
theorem sharpnessReferenceOrbitNormShiftLe {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} (hB : 2 ≤ B) {Y : ℝ} (hY : 2 ≤ Y) (k : ℕ) :
    |‖(Window.sourceSample Y hY).complexMean
        (fun n => phaseChar ((B : ℝ)^k * profileOrbit B f sharpnessReference n))‖ -
      ‖(Window.sourceSample Y hY).complexMean
        (fun n => phaseChar ((B : ℝ)^n * profileSeries B f sharpnessReference))‖| ≤
      2 * k / ((Window.source Y).card : ℝ) :=
  (abs_norm_sub_norm_le _ _).trans (sharpnessReferenceOrbitShiftLe hf hB hY k)

end LambertDigits.Profiles.Adaptive
