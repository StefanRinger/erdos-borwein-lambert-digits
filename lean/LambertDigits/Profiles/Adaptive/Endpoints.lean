import LambertDigits.Profiles.Adaptive.Assumptions
import LambertDigits.Profiles.Adaptive.WindowChains
import LambertDigits.Profiles.Adaptive.BoundedSpread

/-! # Reviewable endpoint contracts for the new window

The remaining positive analytic conclusion is an explicit parameter. These conditional
assemblies are not reported as closed proofs of Theorem or Theorem.
-/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: thm:K (Theorem 8.1), conditional only on the open positive proposition F.24. -/
theorem profileNormalityCriterion
    (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔ SpreadDiverges s := by
  constructor
  · intro hn
    by_contra hs
    exact boundedSpreadNonNormality f ψ N c Γ s B hf hK hB (boundedSpreadOfNotDiverges hs) hn
  · exact hpositive f ψ N c Γ s B hf hK hB

/-- Paper: thm:K (Theorem 8.1), both criteria and the all-or-no-base assertion.
The remaining positive parameter is listed in Assumptions.lean and is not claimed proved. -/
theorem profileCriterion
    (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) :
    (∀ B : ℕ, 2 ≤ B →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔ SpreadDiverges s)) ∧
    (SpreadDiverges s ↔ RootVariationDiverges ψ) ∧
    ((∀ B : ℕ, 2 ≤ B → LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) ∨
      (∀ B : ℕ, 2 ≤ B → ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ))) := by
  refine ⟨fun B hB => profileNormalityCriterion hpositive hf hK hB,
    hK.spreadDivergesIffRootVariation, ?_⟩
  by_cases hs : SpreadDiverges s
  · exact Or.inl (fun B hB => hpositive f ψ N c Γ s B hf hK hB hs)
  · exact Or.inr (fun B hB =>
      boundedSpreadNonNormality f ψ N c Γ s B hf hK hB (boundedSpreadOfNotDiverges hs))

/-- Paper: lem:floors (Lemma 8.2) and thm:main-profile (Main Theorem),
the criterion part, conditional only on F.24. The named examples of E
are separate targets and are not asserted by this head.
-/
theorem smoothProfileCriterion
    (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {φ : ℝ → ℝ} {ψ : ℕ → ℤ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G) (hψ : IntegerRealization φ ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔
      Tendsto (fun x : ℝ => deriv φ x * Real.sqrt x) atTop atTop := by
  obtain ⟨Nψ, _, hK⟩ := smoothFloorProfile hφ hψ
  exact (profileNormalityCriterion hpositive hf hK hB).trans
    (smoothSpreadNatIffReal hφ)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.profileNormalityCriterion
#print axioms LambertDigits.Profiles.Adaptive.profileCriterion
#print axioms LambertDigits.Profiles.Adaptive.smoothProfileCriterion
