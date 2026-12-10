import LambertDigits.Profiles.Adaptive.ExamplesEventual
import LambertDigits.Profiles.Adaptive.ExamplesLogarithms
import LambertDigits.Profiles.Adaptive.ExamplesPolynomials

/-! # The eventual smooth formulation and all examples of Main Theorem
-/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: thm:main-profile (Main Theorem), the exact eventual smooth criterion.
Arbitrary finite initial integer profile values are encoded by IntegerRealization.
-/
theorem eventualSmoothProfileCriterion (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {φ : ℝ → ℝ} {ψ : ℕ → ℤ}
    {a G : ℝ} (ha : 0 < a) (hG : 1 ≤ G)
    (hdiff : ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ φ x)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < deriv φ x)
    (hcompare : ∃ X : ℝ, ∀ x x' : ℝ, X ≤ x → X ≤ x' →
      |x - x'| ≤ a * sqrt x → deriv φ x' ≤ G * deriv φ x)
    (hψ : IntegerRealization φ ψ) {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔
      Tendsto (fun x : ℝ => deriv φ x * sqrt x) atTop atTop := by
  obtain ⟨N, hφ⟩ := eventualSmoothProfile ha hG hdiff hpos hcompare
  exact smoothProfileCriterion hpositive hf hφ hψ hB

/-- Paper: thm:main-profile (Main Theorem), the criterion and both example families. This provider is conditional only on the separately assembled Proposition.
-/
theorem mainProfileWithExamples (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {B : ℕ} (hB : 2 ≤ B) :
    (∀ (φ : ℝ → ℝ) (ψ : ℕ → ℤ) (a G : ℝ), 0 < a → 1 ≤ G →
      (∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ φ x) →
      (∀ᶠ x : ℝ in atTop, 0 < deriv φ x) →
      (∃ X : ℝ, ∀ x x' : ℝ, X ≤ x → X ≤ x' →
        |x - x'| ≤ a * sqrt x → deriv φ x' ≤ G * deriv φ x) →
      IntegerRealization φ ψ →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔
        Tendsto (fun x : ℝ => deriv φ x * sqrt x) atTop atTop)) ∧
    (∀ (C c : ℝ), 0 < C → ∀ ψ : ℕ → ℤ,
      IntegerRealization (fun x : ℝ => C * x ^ c) ψ →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔ 1 / 2 < c)) ∧
    (∀ (P : Polynomial ℝ), 0 < P.natDegree → ∀ ψ : ℕ → ℤ,
      (∀ᶠ n : ℕ in atTop, (ψ n : ℝ) = P.eval (n : ℝ)) →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ ψ a G ha hG hdiff hpos hcompare hψ
    exact eventualSmoothProfileCriterion hpositive hf ha hG hdiff hpos hcompare hψ hB
  · intro C c hC ψ hψ
    exact powerProfileNormalIff hpositive hf hC hψ hB
  · intro P hdeg ψ hψ
    exact polynomialProfileNormal hpositive hf P hdeg ψ hψ hB

/-- Paper: cor:sqrt (Corollary 8.3(a,b)), every explicitly named example,
including nonpositive powers and either leading sign of the polynomial. -/
theorem profileExamples (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {B : ℕ} (hB : 2 ≤ B) :
    (∀ (P : Polynomial ℝ), IntegerValuedPolynomial P → 0 < P.natDegree →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f (polynomialProfile P))) ∧
    (∀ (c : ℝ), 0 < c → ∀ ψ : ℕ → ℤ,
      IntegerRealization (fun x : ℝ => c * x) ψ →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) ∧
    (∀ ψ : ℕ → ℤ, IntegerRealization (fun x : ℝ => x * log x) ψ →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) ∧
    (∀ (C c : ℝ), 0 < C → ∀ ψ : ℕ → ℤ,
      IntegerRealization (fun x : ℝ => C * x ^ c) ψ →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔ 1 / 2 < c)) ∧
    (∀ ψ : ℕ → ℤ, IntegerRealization (fun x => sqrt x * log (2+x)) ψ →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) ∧
    (∀ ψ : ℕ → ℤ,
      IntegerRealization (fun x => sqrt x * log (log (exp (exp 1)+x))) ψ →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) ∧
    (∀ ψ : ℕ → ℤ, IntegerRealization (fun x : ℝ => log (1+x)) ψ →
      ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP hdeg
    exact integerValuedPolynomialNormal hpositive hf P hP hdeg hB
  · intro c hc ψ hψ
    exact linearProfileNormal hpositive hf hc hψ hB
  · intro ψ hψ
    exact xLogXProfileNormal hpositive hf hψ hB
  · intro C c hC ψ hψ
    exact powerProfileNormalIff hpositive hf hC hψ hB
  · intro ψ hψ
    exact rootLogProfileNormal hpositive hf hψ hB
  · intro ψ hψ
    exact rootLogLogProfileNormal hpositive hf hψ hB
  · intro ψ hψ
    exact logProfileNotNormal hf hψ hB

end LambertDigits.Profiles.Adaptive
