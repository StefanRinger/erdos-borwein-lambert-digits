import LambertDigits.Profiles.Adaptive.PositiveSpread
import LambertDigits.Profiles.Adaptive.Endpoints

/-! # Closed integer and smooth profile criteria at the square-root window -/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: thm:K (Theorem 8.1), the closed criterion in each integer base. -/
theorem profileNormalityCriterionComplete
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔ SpreadDiverges s :=
  profileNormalityCriterion positiveSpreadNormality hf hK hB

/-- Paper: thm:K (Theorem 8.1), both equivalent spread tests and the
literal assertion that every integer base works or none does. -/
theorem profileCriterionComplete
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) :
    (∀ B : ℕ, 2 ≤ B →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔ SpreadDiverges s)) ∧
    (SpreadDiverges s ↔ RootVariationDiverges ψ) ∧
    ((∀ B : ℕ, 2 ≤ B → LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) ∨
      (∀ B : ℕ, 2 ≤ B → ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ))) :=
  profileCriterion positiveSpreadNormality hf hK

/-- Paper: lem:floors (Lemma 8.2), the complete normality criterion for
smooth profiles with arbitrary integer values at finitely many initial arguments. -/
theorem smoothProfileCriterionComplete
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {φ : ℝ → ℝ} {ψ : ℕ → ℤ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G) (hψ : IntegerRealization φ ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔
      Tendsto (fun x : ℝ => deriv φ x * Real.sqrt x) atTop atTop :=
  smoothProfileCriterion positiveSpreadNormality hf hφ hψ hB

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.profileNormalityCriterionComplete
#print axioms LambertDigits.Profiles.Adaptive.profileCriterionComplete
#print axioms LambertDigits.Profiles.Adaptive.smoothProfileCriterionComplete
