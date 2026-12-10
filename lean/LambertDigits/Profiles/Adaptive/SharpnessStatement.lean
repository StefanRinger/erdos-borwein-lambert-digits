import LambertDigits.Profiles.Adaptive.Definitions
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # The full sharpness statement

This file records the full asymptotic existence statement of Remark.
Its constructive proof is `LambertDigits.Profiles.Adaptive.windowSharpness` in `WindowSharpness`;
the geometric and arithmetic components use one actual stage schedule.
-/

noncomputable section
open Filter Real
open scoped Topology ContDiff

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). All properties of
the required profile on its eventual domain `[xφ,∞)`, as in Lemma.
Its values outside that domain are arbitrary total-function extensions.
-/
structure SharpnessProfile (W : ℝ → ℝ) (G : ℝ) (φ : ℝ → ℝ) : Prop where
  smoothIncreasingTail : ∃ N : ℕ, ContDiffOn ℝ ∞ φ (Set.Ici (N : ℝ)) ∧
    StrictMonoOn φ (Set.Ici (N : ℝ)) ∧ ∀ x : ℝ, (N : ℝ) ≤ x → 0 < deriv φ x
  linearGrowth : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, |φ x| ≤ C * x
  derivativeComparison : ∃ X₀ : ℝ, 0 ≤ X₀ ∧
    ∀ x x' : ℝ, X₀ ≤ x → X₀ ≤ x' → |x' - x| ≤ W x →
      G⁻¹ ≤ deriv φ x' / deriv φ x ∧ deriv φ x' / deriv φ x ≤ G
  rootIncrements : Tendsto (fun x : ℝ => φ (x + sqrt x) - φ x) atTop atTop
  notNormal : ∀ f : ℕ → ℕ, IsFactorCount f → ∀ B : ℕ, 2 ≤ B →
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (profileSeries B f (fun n : ℕ => ⌊φ (n : ℝ)⌋))

/-- Optional stronger construction interface: global smoothness is not
inserted as an extra requirement in the literal asymptotic target. -/
structure GlobalSharpnessProfile (W : ℝ → ℝ) (G : ℝ) (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  increasing : StrictMono φ
  derivativePos : ∀ x : ℝ, 0 < deriv φ x
  linearGrowth : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, |φ x| ≤ C * x
  derivativeComparison : ∃ X₀ : ℝ, 0 ≤ X₀ ∧
    ∀ x x' : ℝ, X₀ ≤ x → X₀ ≤ x' → |x' - x| ≤ W x →
      G⁻¹ ≤ deriv φ x' / deriv φ x ∧ deriv φ x' / deriv φ x ≤ G
  rootIncrements : Tendsto (fun x : ℝ => φ (x + sqrt x) - φ x) atTop atTop
  notNormal : ∀ f : ℕ → ℕ, IsFactorCount f → ∀ B : ℕ, 2 ≤ B →
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (profileSeries B f (fun n : ℕ => ⌊φ (n : ℝ)⌋))

/-- Paper: rem:profile-window-sharpness (Remark F.34). A globally smooth
construction supplies the literal eventual-domain target without changing W.
-/
theorem GlobalSharpnessProfile.toSharpnessProfile {W φ : ℝ → ℝ} {G : ℝ}
    (h : GlobalSharpnessProfile W G φ) : SharpnessProfile W G φ := by
  refine ⟨⟨0, h.smooth.contDiffOn, h.increasing.strictMonoOn _, ?_⟩,
    h.linearGrowth, h.derivativeComparison, h.rootIncrements, h.notNormal⟩
  intro x _
  exact h.derivativePos x

/-- Paper: rem:profile-window-sharpness (Remark F.34). The exact
existence statement, including every prescribed positive sub-root window and
both prime-factor counts in every respective integer base. No regularity
of `W` is imposed. Its proof is `windowSharpness` in `WindowSharpness.lean`.
-/
def WindowSharpness : Prop :=
  ∀ W : ℝ → ℝ, (∀ x : ℝ, 0 < x → 0 < W x) →
    Tendsto (fun x : ℝ => W x / sqrt x) atTop (𝓝 0) →
    ∀ G : ℝ, 1 < G → ∃ φ : ℝ → ℝ, SharpnessProfile W G φ

end LambertDigits.Profiles.Adaptive
