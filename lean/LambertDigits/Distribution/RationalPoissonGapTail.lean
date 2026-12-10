import LambertDigits.Foundations.Analytic.RationalPoissonGapTailScales

/-!
# Closed assembly heads for the literal absolute Poisson kernel tail

The full signed integer tail and the actual active prime-window mean
are retained. Summability, the quantitative rate, and uniform vanishing
on every real inner scale are explicit.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped Classical Topology BigOperators

namespace LambertDigits.Distribution

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), closed assembly
head for the literal absolute signed tail; Framework predecessor:
`LambertDigits.Foundations.Analytic.rationalPoissonGapTailBound`.
-/
theorem rationalPoissonGapTailBound {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ℝ, 0 ≤ μ → ∀ L : ℝ, 1 ≤ L →
      ∀ H : ℕ, 1 ≤ H →
      Summable (fun b : ℤ => if H < b.natAbs then
        ‖poissonDifferenceMean μ
          (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ∧
      (∑' b : ℤ, if H < b.natAbs then
        ‖poissonDifferenceMean μ
          (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ≤
        C * (μ / (H : ℝ)^2 + L / H) :=
  LambertDigits.Foundations.Analytic.rationalPoissonGapTailBound hr ht

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), closed assembly
head for the literal absolute signed tail; Framework predecessor:
`LambertDigits.Foundations.Analytic.rationalPoissonGapTailUniform`.
-/
theorem rationalPoissonGapTailUniform {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 * lambda X →
      (∑' b : ℤ, if H X < b.natAbs then
        ‖poissonDifferenceMean μ
          (fun J => kernel (L₀ X) ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ≤ ε :=
  LambertDigits.Foundations.Analytic.rationalPoissonGapTailUniform hr ht ε hε

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), closed assembly
head for the literal absolute signed tail; Framework predecessor:
`LambertDigits.Foundations.Analytic.activeOriginalPoissonGapTailBounds`.
-/
theorem activeOriginalPoissonGapTailBounds {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (sqrt X) X,
      Summable (fun b : ℤ => if H X < b.natAbs then
        ‖poissonDifferenceMean (activeTwoMean P₀ X u)
          (fun J => kernel (L₀ X) ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ∧
      (∑' b : ℤ, if H X < b.natAbs then
        ‖poissonDifferenceMean (activeTwoMean P₀ X u)
          (fun J => kernel (L₀ X) ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ≤
        C * (activeTwoMean P₀ X u / (H X : ℝ)^2 + L₀ X / H X) :=
  LambertDigits.Foundations.Analytic.activeOriginalPoissonGapTailBounds hr ht

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), closed assembly
head for the literal absolute signed tail; Framework predecessor:
`LambertDigits.Foundations.Analytic.activeOriginalPoissonGapTailUniform`.
-/
theorem activeOriginalPoissonGapTailUniform {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (sqrt X) X,
      (∑' b : ℤ, if H X < b.natAbs then
        ‖poissonDifferenceMean (activeTwoMean P₀ X u)
          (fun J => kernel (L₀ X) ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ≤ ε :=
  LambertDigits.Foundations.Analytic.activeOriginalPoissonGapTailUniform hr ht ε hε

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.rationalPoissonGapTailBound
#print axioms LambertDigits.Distribution.rationalPoissonGapTailUniform
#print axioms LambertDigits.Distribution.activeOriginalPoissonGapTailBounds
#print axioms LambertDigits.Distribution.activeOriginalPoissonGapTailUniform
