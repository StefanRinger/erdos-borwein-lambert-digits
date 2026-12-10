import LambertDigits.Foundations.Analytic.PaperRecordedPhaseSum
import LambertDigits.Foundations.Analytic.OriginalSignedArcKernel
import LambertDigits.Foundations.Analytic.SignedPoissonWeightSum
import LambertDigits.Foundations.Analytic.BoundedSignedOriginalKernel

/-! # Literal signed low-frequency assembly on every real inner scale

Both displayed assertions of the corresponding statement are retained: the original signed Low
term, its actual capped-record source mean, and the full absolute Poisson
weight sum. The exact t-arc normalization and arbitrary bounded complex
periodic source weights have separate closed heads.
-/

noncomputable section
open Finset Filter Real MeasureTheory LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois LambertDigits.Foundations.Analytic
open scoped BigOperators Topology Classical
namespace LambertDigits.Distribution
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-low-weighted (Equation C.12); Source declaration:
`LambertDigits.Foundations.Analytic.paperLowWeightedUniform`. The original signed Low and the
actual Q-record mean agree up to a uniform vanishing real-source error.
-/
theorem paperLowWeightedUniform {r : ℕ} (hr : 0<r) (R γ : ℕ)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      ‖originalSignedLowContribution d r R γ X u -
        ∑b∈nonzeroSignedGaps (H X),
          signedPoissonKernelWeight r t (activeTwoMean d.factors.P₀ X u) (L₀ X) b *
            paperRecordedPairMean d r R γ X u b‖≤ε :=
  LambertDigits.Foundations.Analytic.paperLowWeightedUniform d hr R γ ε hε

/-- Paper: eq:res-low-weighted (Equation C.12), both printed conclusions
in one closed head.
-/
theorem paperLowWeightedWithAbsoluteSum {r : ℕ} (hr : 0<r) (R γ : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ ε : ℝ, 0<ε →
      ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
        ‖originalSignedLowContribution d r R γ X u -
          ∑b∈nonzeroSignedGaps (H X),
            signedPoissonKernelWeight r t (activeTwoMean d.factors.P₀ X u) (L₀ X) b *
              paperRecordedPairMean d r R γ X u b‖≤ε ∧
        Summable (fun b : ℤ => ‖signedPoissonKernelWeight r t
          (activeTwoMean d.factors.P₀ X u) (L₀ X) b‖) ∧
        (∑' b : ℤ, ‖signedPoissonKernelWeight r t
          (activeTwoMean d.factors.P₀ X u) (L₀ X) b‖)≤C := by
  obtain ⟨C,hC,hweight⟩ := LambertDigits.Foundations.Analytic.activeOriginalPoissonWeightSumUniform
    hr (lt_of_lt_of_le Nat.zero_lt_one d.one_le_t)
  refine ⟨C,hC,?_⟩
  intro ε hε
  filter_upwards [paperLowWeightedUniform d hr R γ ε hε,hweight] with X hLow hW
  intro u hu
  exact ⟨hLow u hu,hW d.factors.P₀ u hu⟩

/-- Paper: eq:res-low-weighted (Equation C.12), the original Fourier
integral on all t arcs, with the single literal Jacobian 1/t. Source declaration: `LambertDigits.Foundations.Analytic.originalSignedLowContributionEqIntegral`.
-/
theorem paperLowWeightedArcUniform {r : ℕ} (hr : 0<r) (R γ : ℕ)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      ‖(∑b∈nonzeroSignedGaps (H X), ∫v,
          (eta (L₀ X*v):ℂ)*((1/(t:ℂ))*∑j:Fin t,
            originalSignedPairPhaseMean d r R γ b u (((j.val:ℝ)+v)/(t:ℝ)))
              ∂frequencyMass) -
        ∑b∈nonzeroSignedGaps (H X),
          signedPoissonKernelWeight r t (activeTwoMean d.factors.P₀ X u) (L₀ X) b *
            paperRecordedPairMean d r R γ X u b‖≤ε := by
  filter_upwards [paperLowWeightedUniform d hr R γ ε hε,
    L₀_tendsto.eventually_ge_atTop 4] with X hLow hL
  intro u hu
  have heq := originalSignedLowContributionEqIntegral d r R γ hL u
  simp_rw [originalSignedArcSourceMeanEq d] at heq
  rw [←heq]
  exact hLow u hu

/-- Paper: eq:res-low-weighted (Equation C.12), A_Q is literally the
original real source average of the finite phase-product sum. Source declaration: `LambertDigits.Foundations.Analytic.paperRecordedPairMeanEqPhaseSum`.
-/
theorem paperRecordedPairMeanEqPhaseSum (r R γ : ℕ) (X u : ℝ) (b : ℤ) :
    paperRecordedPairMean d r R γ X u b =
      sourcesMean u (fun n => ∑φ∈range t,
        paperRecordedPhaseTest d r R γ X φ (n:ℤ) *
          paperRecordedPhaseTest d r R γ X φ ((n:ℤ)+b)) :=
  LambertDigits.Foundations.Analytic.paperRecordedPairMeanEqPhaseSum d r R γ X u b

/-- Paper: eq:res-low-weighted (Equation C.12), arbitrary complex
weights bounded by a fixed M and periodic at the actual printed Q.
-/
theorem paperPeriodicKernelBoundedUniform (M : ℝ) (hM : 0≤M)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop,
      ∀r:ℕ, 0<r → ∀u∈Set.Icc (sqrt X) X,
      ∀g:ℤ→ℕ→ℂ,
        (∀b∈nonzeroSignedGaps (H X),∀n,‖g b n‖≤M) →
        (∀b∈nonzeroSignedGaps (H X),Function.Periodic (g b) (LambertDigits.Arithmetic.Model.PaperParameter.Q X)) →
          ‖originalSignedKernelSum d r X u (H X) g -
            originalSignedModelKernelSum d r X u (H X) g‖≤ε := by
  filter_upwards [dynamicSignedOriginalKernelBoundedUniform d M hM ε hε,
    paperParametersUniform d] with X hmodel hparam
  intro r hr u hu g hg hperiod
  obtain ⟨hS,htQ,hQ,hInner⟩ := hparam
  obtain ⟨hPU,hQpow,hQtwo,hcop⟩ := hInner u hu
  exact hmodel r hr u hu (LambertDigits.Arithmetic.Model.PaperParameter.Q X) hQ hQtwo hQpow
    (fun p hp => paperWindowPrimesCoprimeModulus X u hp) g hg hperiod

/-- Paper: eq:res-low-weighted (Equation C.12), the exact source
boundary for arbitrary bounded complex weights. Source declaration:
`LambertDigits.Foundations.Analytic.sourceComplexShiftBoundary`.
-/
theorem sourceComplexShiftBoundary (F : ℕ → ℂ) {u M : ℝ}
    (hu : 0<u) (hM : 0≤M) (hF : ∀n,‖F n‖≤M) (b : ℕ) :
    ‖sourcesMean u (fun n => F (n+b))-sourcesMean u F‖≤2*(b:ℝ)*M/u :=
  LambertDigits.Foundations.Analytic.sourceComplexShiftBoundary F hu hM hF b

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.paperLowWeightedUniform
#print axioms LambertDigits.Distribution.paperLowWeightedWithAbsoluteSum
#print axioms LambertDigits.Distribution.paperLowWeightedArcUniform
#print axioms LambertDigits.Distribution.paperRecordedPairMeanEqPhaseSum
#print axioms LambertDigits.Distribution.paperPeriodicKernelBoundedUniform
#print axioms LambertDigits.Distribution.sourceComplexShiftBoundary
