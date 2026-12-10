import LambertDigits.Foundations.Analytic.OriginalSignedFourierBoundary

/-! the literal signed Fourier display with its original source average.
-/

noncomputable section
open Filter Finset Real MeasureTheory LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Partial
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-pair-fourier (Equation C.5), the actual finite source
average commutes with the fixed character integral; its real denominator
is unchanged. -/
theorem sourceMeanIntegral (u : ℝ) (F : ℕ → ℝ → ℂ)
    (hF : ∀ n ∈ LambertDigits.Arithmetic.Model.sample u, Continuous (F n)) :
    (∫ θ, sourcesMean u (fun n => F n θ) ∂frequencyMass) =
      sourcesMean u (fun n => ∫ θ, F n θ ∂frequencyMass) := by
  unfold sourcesMean
  rw [integral_div, integral_finsetSum]
  intro n hn
  exact (hF n hn).continuousOn.integrableOn_Icc

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-pair-fourier (Equation C.5), the displayed source
average of the individual Fourier integrals, with both original marks. -/
def originalSignedFourierLiteral (r R γ H : ℕ) (u : ℝ) : ℂ :=
  ∑ b ∈ nonzeroSignedGaps H,
    sourcesMean u (fun n =>
      (if originalClass d r R γ n then (1 : ℂ) else 0) *
      (if originalClass d r R γ (((n : ℤ)+b).toNat) then (1 : ℂ) else 0) *
      (∫ θ, ePhase (θ * (((d.exponent (((n : ℤ)+b).toNat) : ℤ) -
        d.exponent n - (r : ℤ)*b : ℤ) : ℝ)) ∂frequencyMass))

/-- Paper: eq:res-pair-fourier (Equation C.5), no source guard remains
in the printed expression once every actual shifted source is positive. -/
theorem originalSignedFourierIntegralOrder (r R γ H : ℕ) (u : ℝ)
    (hpos : ∀ b ∈ nonzeroSignedGaps H, ∀ n ∈ LambertDigits.Arithmetic.Model.sample u,
      0 < (n : ℤ)+b) :
    (∑ b ∈ nonzeroSignedGaps H,
      ∫ θ, originalSignedPairPhaseMean d r R γ b u θ ∂frequencyMass) =
        originalSignedFourierLiteral d r R γ H u := by
  unfold originalSignedFourierLiteral
  apply sum_congr rfl
  intro b hb
  unfold originalSignedPairPhaseMean
  rw [sourceMeanIntegral]
  · unfold sourcesMean
    congr 1
    apply sum_congr rfl
    intro n hn
    dsimp only
    rw [integral_const_mul]
    simp only [hpos b hb n hn, true_and]
    split_ifs <;> simp_all
  · intro n hn
    exact continuous_const.mul
      (continuous_ePhase.comp (continuous_id.mul continuous_const))

/-- Paper: eq:res-pair-fourier (Equation C.5), the literal displayed
identity: both nonzero signed gaps, both original marks, the original
integer exponent, the individual character integral inside the finite
source average, and an error uniform at every real sqrt(X)≤u≤X. -/
theorem originalSignedFourierLiteralUniform {r : ℕ} (hr : 0 < r) (R γ : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖(∑ b ∈ nonzeroSignedGaps (H X),
        sourcesMean u (fun n =>
          (if originalClass d r R γ n then (1 : ℂ) else 0) *
          (if originalClass d r R γ (((n : ℤ)+b).toNat) then (1 : ℂ) else 0) *
          (∫ θ, ePhase (θ * (((d.exponent (((n : ℤ)+b).toNat) : ℤ) -
            d.exponent n - (r : ℤ)*b : ℤ) : ℝ)) ∂frequencyMass))) -
        ((2 * d.collision r R γ u : ℝ) : ℂ)‖ ≤ ε := by
  filter_upwards [originalSignedFourierBoundaryUniform d hr R γ ε hε,
    originalSignedSourcesPositiveUniform] with X hbound hpositive
  intro u hu
  change ‖originalSignedFourierLiteral d r R γ (H X) u -
    ((2 * d.collision r R γ u : ℝ) : ℂ)‖ ≤ ε
  rw [← originalSignedFourierIntegralOrder d r R γ (H X) u (hpositive u hu)]
  exact hbound u hu

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.sourceMeanIntegral
#print axioms LambertDigits.Foundations.Analytic.originalSignedFourierIntegralOrder
#print axioms LambertDigits.Foundations.Analytic.originalSignedFourierLiteralUniform
