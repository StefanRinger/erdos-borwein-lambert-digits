import LambertDigits.Profiles.Adaptive.Smooth

/-! # A common natural threshold for the eventual real hypotheses of Main Theorem
-/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: lem:floors (Lemma 8.2) and thm:main-profile (Main Theorem).
The three eventual real thresholds can be replaced by one natural threshold.
-/
theorem eventualSmoothProfile {φ : ℝ → ℝ} {a G : ℝ}
    (ha : 0 < a) (hG : 1 ≤ G)
    (hdiff : ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ φ x)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < deriv φ x)
    (hcompare : ∃ X : ℝ, ∀ x x' : ℝ, X ≤ x → X ≤ x' →
      |x - x'| ≤ a * sqrt x → deriv φ x' ≤ G * deriv φ x) :
    ∃ N : ℕ, SmoothProfile φ N a G := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hdiff
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hpos
  obtain ⟨X₂, hX₂⟩ := hcompare
  let X : ℝ := max X₀ (max X₁ X₂)
  let N : ℕ := ⌈X⌉₊
  have hXN : X ≤ (N : ℝ) := Nat.le_ceil X
  have hX₀N : X₀ ≤ (N : ℝ) := (le_max_left _ _).trans hXN
  have hX₁N : X₁ ≤ (N : ℝ) :=
    (le_trans (le_max_left X₁ X₂) (le_max_right X₀ (max X₁ X₂))).trans hXN
  have hX₂N : X₂ ≤ (N : ℝ) :=
    (le_trans (le_max_right X₁ X₂) (le_max_right X₀ (max X₁ X₂))).trans hXN
  refine ⟨N, ha, hG, ?_, ?_, ?_⟩
  · intro x hx
    exact hX₀ x (hX₀N.trans hx)
  · intro x hx
    exact hX₁ x (hX₁N.trans hx)
  · intro x x' hx hx' hw
    exact hX₂ x x' (hX₂N.trans hx) (hX₂N.trans hx') hw

end LambertDigits.Profiles.Adaptive
