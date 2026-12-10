import LambertDigits.Profiles.Adaptive.ProfileWeyl

/-! # The decreasing profile branch uses the original frequency -1 -/
noncomputable section
open Filter
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Laws
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), monotone reflection.
-/
theorem profileSeriesNeg (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ) :
    profileSeries B f (fun k => -ψ k) = -profileSeries B f ψ := by
  simp only [profileSeries, Int.cast_neg, neg_div, tsum_neg]

/-- Paper: prop:bounded (Proposition F.33), final contradiction.
The decreasing branch uses the negative frequency of the original normal
number, with no additional normality-reflection hypothesis.
-/
theorem negCenteredNormalWeyl {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B)
    (hnormal : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ))
    (Y : ℕ → ℝ) (hY : ∀ i, 2 ≤ Y i) (hYtop : Tendsto Y atTop atTop)
    (h : ℕ → ℕ) :
    Tendsto (fun i => ‖(Window.sourceSample (Y i) (hY i)).complexMean
      (fun n => phaseChar (profileOrbit B f (centeredCoefficients (fun k => -ψ k) (h i)) n))‖)
      atTop (𝓝 0) := by
  have hw := (sourceNormalWeyl hB hnormal Y hY hYtop (-1 : ℤ) (by norm_num)).norm
  simp only [norm_zero] at hw
  apply hw.congr'
  apply Eventually.of_forall
  intro i
  have hc := centeredOrbitMeanNorm (Window.sourceSample _ (hY i)) (fun n => n)
    hf hK.neg hB (h i) (1 : ℤ)
  simp_rw [profileOrbitPhase hf hK.neg hB] at hc
  simpa only [Int.cast_one, one_mul, profileSeriesNeg, Int.cast_neg,
    neg_one_mul, mul_neg] using hc.symm

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.profileSeriesNeg
#print axioms LambertDigits.Profiles.Adaptive.negCenteredNormalWeyl
