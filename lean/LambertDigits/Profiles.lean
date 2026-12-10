import LambertDigits.VocabularyCore

/-! # The profile criterion

English statements for the paper.
-/

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology symmDiff
namespace LambertDigits

/-- Theorem 8.1 (thm:K). A regular integer profile gives normal series exactly when its root-window spread diverges, with the equivalent root variation and the all-or-no-base dichotomy. -/
theorem profile_series_normal_iff_spread_diverges :
    ∀ {f : ℕ → ℕ} (hf : isFactorCount f)
        {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
        (hK : ProfileRegularity ψ N c Γ s),
    (∀ B : ℕ, 2 ≤ B →
      (isNormal B (profileSeries B f ψ) ↔ spreadDiverges s)) ∧
    (spreadDiverges s ↔ rootVariationDiverges ψ) ∧
    ((∀ B : ℕ, 2 ≤ B → isNormal B (profileSeries B f ψ)) ∨
      (∀ B : ℕ, 2 ≤ B → ¬isNormal B (profileSeries B f ψ))) := by
  exact @LambertDigits.Profiles.Adaptive.profileCriterionComplete

/-- Corollary 8.3 (cor:sqrt). Polynomial, linear, logarithmic, and power profiles have the stated normality classifications, including the sharp exponent threshold one half and arbitrary finite initial values. -/
theorem profile_normality_examples :
    (∀ {f : ℕ → ℕ} (hf : isFactorCount f) {B : ℕ} (hB : 2 ≤ B),
    (∀ (P : Polynomial ℝ), isIntegerValuedPolynomial P → 0 < P.natDegree →
      isNormal B (profileSeries B f (polynomialProfile P))) ∧
    (∀ (c : ℝ), 0 < c → ∀ ψ : ℕ → ℤ,
      integerRealization (fun x : ℝ => c * x) ψ →
      isNormal B (profileSeries B f ψ)) ∧
    (∀ ψ : ℕ → ℤ, integerRealization (fun x : ℝ => x * Real.log x) ψ →
      isNormal B (profileSeries B f ψ)) ∧
    (∀ (C c : ℝ), 0 < C → ∀ ψ : ℕ → ℤ,
      integerRealization (fun x : ℝ => C * x ^ c) ψ →
      (isNormal B (profileSeries B f ψ) ↔ 1 / 2 < c)) ∧
    (∀ ψ : ℕ → ℤ, integerRealization (fun x => Real.sqrt x * Real.log (2+x)) ψ →
      isNormal B (profileSeries B f ψ)) ∧
    (∀ ψ : ℕ → ℤ,
      integerRealization (fun x => Real.sqrt x * Real.log (Real.log (Real.exp (Real.exp 1)+x))) ψ →
      isNormal B (profileSeries B f ψ)) ∧
    (∀ ψ : ℕ → ℤ, integerRealization (fun x : ℝ => Real.log (1+x)) ψ →
      ¬ isNormal B (profileSeries B f ψ))) ∧
    (∀ {f : ℕ → ℕ} (hf : isFactorCount f)
        (P : Polynomial ℝ) (hdeg : 0 < P.natDegree) (ψ : ℕ → ℤ)
        (hψ : ∀ᶠ n : ℕ in atTop, (ψ n : ℝ) = P.eval (n : ℝ))
        {B : ℕ} (hB : 2 ≤ B),
    isNormal B (profileSeries B f ψ)) := by
  exact ⟨@LambertDigits.Distribution.profileExamples,
    @LambertDigits.Distribution.profilePolynomialNormal⟩

end LambertDigits
