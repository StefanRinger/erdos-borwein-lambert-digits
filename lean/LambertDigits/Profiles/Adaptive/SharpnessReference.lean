import LambertDigits.Profiles.Adaptive.ExamplesPowerAnalysis
import LambertDigits.Profiles.Adaptive.BoundedSpread

/-! # The exact square-root reference profile in the sharpness construction -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34), the smooth reference.
-/
def sharpnessReferenceReal (x : ℝ) : ℝ := 4 * sqrt x + 1 / 2

/-- Paper: rem:profile-window-sharpness (Remark F.34), the literal integer reference.
-/
def sharpnessReference (n : ℕ) : ℤ := ⌊sharpnessReferenceReal n⌋

/-- Paper: rem:profile-window-sharpness (Remark F.34), adding a constant
does not alter any derivative comparison in Lemma.
-/
theorem SmoothProfile.addConstant {φ : ℝ → ℝ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G) (a : ℝ) :
    SmoothProfile (fun x => φ x + a) N c G := by
  refine ⟨hφ.widthPos, hφ.gammaGeOne, ?_, ?_, ?_⟩
  · intro x hx
    exact (hφ.differentiable x hx).add_const a
  · intro x hx
    simpa only [deriv_add_const] using hφ.derivativePos x hx
  · intro x x' hx hx' hd
    simpa only [deriv_add_const] using hφ.comparison x x' hx hx' hd

/-- Paper: rem:profile-window-sharpness (Remark F.34), the exact reference
is monotone at every nonnegative integer argument.
-/
theorem sharpnessReferenceMonotone : Monotone sharpnessReference := by
  intro a b hab
  apply Int.floor_mono
  dsimp [sharpnessReferenceReal]
  have hroot : sqrt (a : ℝ) ≤ sqrt (b : ℝ) :=
    sqrt_le_sqrt (by exact_mod_cast hab)
  linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34), the closed
bounded-spread hypotheses for the literal rounded square root.
-/
theorem sharpnessReferenceData :
    ∃ (N : ℕ) (G : ℝ) (s : ℕ → ℝ),
      ProfileClass sharpnessReference N 1 G s ∧ BoundedSpread s := by
  obtain ⟨N, hφ⟩ := powerProfileSmooth (C := 4) (c := 1 / 2)
    (by norm_num) (by norm_num)
  have hφ' : SmoothProfile sharpnessReferenceReal N 1
      ((2 : ℝ) ^ |(1 / 2 : ℝ) - 1|) := by
    change SmoothProfile (fun x : ℝ => 4 * sqrt x + 1 / 2) N 1
      ((2 : ℝ) ^ |(1 / 2 : ℝ) - 1|)
    simpa only [sharpnessReferenceReal, Real.sqrt_eq_rpow] using
      hφ.addConstant (1 / 2)
  have hψ : IntegerRealization sharpnessReferenceReal sharpnessReference :=
    Eventually.of_forall fun _ => rfl
  obtain ⟨Nψ, _, hK⟩ := smoothFloorProfile hφ' hψ
  refine ⟨Nψ, _, _, hK, boundedSpreadOfNotDiverges ?_⟩
  intro hdiv
  have hreal := smoothSpreadNatToReal hφ' hdiv
  change Tendsto (fun x : ℝ =>
    deriv (fun y : ℝ => 4 * sqrt y + 1 / 2) x * sqrt x) atTop atTop at hreal
  have hpower : Tendsto
      (fun x : ℝ => deriv (fun y : ℝ => 4 * y ^ (1 / 2 : ℝ)) x * sqrt x)
      atTop atTop := by
    simpa only [sharpnessReferenceReal, Real.sqrt_eq_rpow, deriv_add_const]
      using hreal
  have hbad := (powerSpreadIff (C := 4) (c := 1 / 2)
    (by norm_num) (by norm_num)).mp hpower
  exact (lt_irrefl (1 / 2 : ℝ)) hbad

/-- Paper: rem:profile-window-sharpness (Remark F.34), the fixed reference
is nonnormal for both factor counters and every integer base at least two.
-/
theorem sharpnessReferenceNotNormal {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} (hB : 2 ≤ B) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f sharpnessReference) := by
  obtain ⟨N, G, s, hK, hs⟩ := sharpnessReferenceData
  exact boundedSpreadNonNormality f sharpnessReference N 1 G s B hf hK hB hs

end LambertDigits.Profiles.Adaptive
