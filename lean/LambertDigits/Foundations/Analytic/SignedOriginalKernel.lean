import LambertDigits.Foundations.Analytic.ComplexSourceBoundary
import LambertDigits.Foundations.Analytic.OriginalSignedFourier
import LambertDigits.Partial.DynamicOriginalKernel
import LambertDigits.Collision.PoissonSymmetry

/-!
# Signed original kernels and bounded complex source reflection

The exponent is the actual arithmetic exponent at the signed source.
Negative gaps are reflected by translating both interval endpoints. The
complex weight can be any bounded function; no indicator symmetry is used.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois LambertDigits.Partial
open scoped BigOperators Topology Classical

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

def originalSignedRealDefect (r : ℕ) (b : ℤ) (n : ℕ) : ℝ :=
  ((d.exponent (signedSource n b) : ℝ) - d.exponent n) / t - (r : ℝ) * b / t

def originalSignedKernelMean (r : ℕ) (X u : ℝ) (b : ℤ) (g : ℕ → ℂ) : ℂ :=
  sourcesMean u (fun n => g n * kernel (L₀ X) (originalSignedRealDefect d r b n))

def signedPoissonKernelWeight (r t : ℕ) (μ L : ℝ) (b : ℤ) : ℂ :=
  poissonDifferenceMean μ (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))

/-- Paper: eq:res-low-weighted (Equation C.12), positive signed gaps
retain the original exponent kernel and the actual source weight. -/
theorem originalSignedKernelPositive (r b : ℕ) (X u : ℝ) (g : ℕ → ℂ) :
    originalSignedKernelMean d r X u (b : ℤ) g =
      originalRealKernelMean d X u b ((r : ℝ) * b / t) g := by
  have hs (n : ℕ) : signedSource n (b : ℤ) = n+b := by
    unfold signedSource
    omega
  simp only [originalSignedKernelMean, originalRealKernelMean,
    originalSignedRealDefect, originalRealDefect, hs, Int.cast_natCast]

/-- Paper: eq:res-low-weighted (Equation C.12), reflecting the
negative gap negates the actual real defect, with no exponent model assumed. -/
theorem originalSignedDefectNegativeShift (r b n : ℕ) :
    originalSignedRealDefect d r (-(b : ℤ)) (n+b) =
      -originalRealDefect d b ((r : ℝ) * b / t) n := by
  have hs : signedSource (n+b) (-(b : ℤ)) = n := by
    unfold signedSource
    omega
  simp only [originalSignedRealDefect, hs, Int.cast_neg, Int.cast_natCast,
    originalRealDefect]
  ring

/-- Paper: eq:res-low-weighted (Equation C.12), negative source
reflection costs the two endpoint strips, bounded by 2*b*M/u for arbitrary
complex weights of norm at most one. -/
theorem originalSignedKernelNegativeBoundary (r b : ℕ) {X u M : ℝ}
    (hu : 0 < u) (hM : 0 ≤ M) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M) :
    ‖originalSignedKernelMean d r X u (-(b : ℤ)) g -
      originalRealKernelMean d X u b ((r : ℝ) * b / t) (fun n => g (n+b))‖ ≤
        2 * (b : ℝ) * M / u := by
  let F : ℕ → ℂ := fun n => g n * kernel (L₀ X)
    (originalSignedRealDefect d r (-(b : ℤ)) n)
  have hF (n : ℕ) : ‖F n‖ ≤ M := by
    dsimp only [F]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hK _)
  have hshift : (fun n => F (n+b)) = fun n =>
      g (n+b) * kernel (L₀ X) (originalRealDefect d b ((r : ℝ) * b / t) n) := by
    funext n
    dsimp only [F]
    rw [originalSignedDefectNegativeShift, kernel_even]
  have hh := sourceComplexShiftBoundary F hu hM hF b
  rw [hshift, norm_sub_rev] at hh
  exact hh

/-- Paper: eq:res-low-weighted (Equation C.12), the actual symmetric
Poisson difference identifies the two rational signs of a gap. -/
theorem signedPoissonKernelWeightNegative (r b : ℕ) (μ L : ℝ) :
    signedPoissonKernelWeight r t μ L (-(b : ℤ)) =
      signedPoissonKernelWeight r t μ L (b : ℤ) := by
  simpa only [signedPoissonKernelWeight, Int.cast_neg, Int.cast_natCast,
    mul_neg, neg_div, sub_neg_eq_add] using
    poisson_kernel_plus_eq_minus μ L ((r : ℝ) * b / t)

/-- Paper: eq:res-low-weighted (Equation C.12), bounded complex
source reflection also controls the genuine model coefficient. -/
theorem signedPoissonWeightedSourceBoundary (r b : ℕ) {μ L u M : ℝ}
    (hμ : 0 ≤ μ) (hu : 0 < u) (hM : 0 ≤ M)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hK : ∀ x : ℝ, ‖kernel L x‖ ≤ M) :
    ‖sourcesMean u (fun n => g (n+b)) * signedPoissonKernelWeight r t μ L (b : ℤ) -
      sourcesMean u g * signedPoissonKernelWeight r t μ L (-(b : ℤ))‖ ≤
        2 * (b : ℝ) * M / u := by
  rw [signedPoissonKernelWeightNegative, ← sub_mul, norm_mul]
  have hW : ‖signedPoissonKernelWeight r t μ L (b : ℤ)‖ ≤ M :=
    norm_poisson_difference_mean_le hμ _ (fun j => hK _)
  calc
    _ ≤ (2 * (b : ℝ) * 1 / u) * M :=
      mul_le_mul (sourceComplexShiftBoundary g hu (by norm_num) hg b) hW
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.originalSignedKernelPositive
#print axioms LambertDigits.Foundations.Analytic.originalSignedDefectNegativeShift
#print axioms LambertDigits.Foundations.Analytic.originalSignedKernelNegativeBoundary
#print axioms LambertDigits.Foundations.Analytic.signedPoissonKernelWeightNegative
#print axioms LambertDigits.Foundations.Analytic.signedPoissonWeightedSourceBoundary
