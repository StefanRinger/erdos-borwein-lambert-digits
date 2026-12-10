import LambertDigits.NumberFields.Binary.Law.Doubled.Rates
import LambertDigits.NumberFields.Binary.Law.Doubled.OriginalRealKernel
import LambertDigits.Partial.RationalOriginalKernel
import LambertDigits.NumberFields.Binary.Law.WeightedKernel

/-!
# Doubled width: Summed original kernels on a rational, translated target grid

The original rational slope and source exponent are retained. The first three proofs specialize the established
WeightedKernel algebra to natural source gaps and allow a fixed signed shift.
The fourth proof adapts the finite comparison from ActiveLowTransfer.
No original collision or excess estimate is assumed.
-/

noncomputable section
open LambertDigits.NumberFields.Binary.Law.WeightedPoisson
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law.Doubled

open LambertDigits.Partial (shiftedRationalProfileSumLe)
variable {ι : Type} [Fintype ι]

/-- The common
two-Poisson profile is summed before estimating the source remainder.
The mean is arbitrary and nonnegative, including every active mean.
-/
theorem shiftedRationalPoissonProfileSumLe (weight : ι → ℕ) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {L : ℝ} (hL : 1 ≤ L) (S : Finset ℕ) (s : ℤ) :
    ‖∑ b ∈ S, WeightedPoisson.mean weight μ hμ
      (fun J => (gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) : ℂ))‖ ≤
      3 * (t : ℝ) * L := by
  have hLp : 0 < L := by linarith
  apply WeightedPoisson.norm_sum_mean_le weight μ hμ S _ (fun _ => 1)
  · intro b hb J
    exact norm_profile_le_one hLp _
  · intro J
    calc
      _ ≤ ∑ b ∈ S,
          ‖(gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ b ∈ S, gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) := by
        apply sum_congr rfl
        intro b hb
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (gridProfile_nonneg L _)]
      _ ≤ _ := shiftedRationalProfileSumLe hr ht hL S s J

/-- Source-envelope
summation after the genuine per-gap coupling. Only the coupling error
receives the gap count; the profile contribution costs `3*t*L`.
-/
theorem shiftedRationalSourceProfileSumLe (weight : ι → ℕ) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {L ε : ℝ} (hL : 1 ≤ L) (S : Finset ℕ) (s : ℤ) (A : ℕ → ℂ)
    (hTest : ∀ b ∈ S, ‖A b - WeightedPoisson.mean weight μ hμ
      (fun J => (gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) : ℂ))‖ ≤ ε) :
    (∑ b ∈ S, (A b).re) ≤ 3 * (t : ℝ) * L + S.card * ε := by
  have hpoint (b : ℕ) (hb : b ∈ S) : (A b).re ≤
      (WeightedPoisson.mean weight μ hμ
        (fun J => (gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) : ℂ))).re + ε := by
    have hh := (Complex.re_le_norm _).trans (hTest b hb)
    rw [Complex.sub_re] at hh
    linarith
  calc
    _ ≤ ∑ b ∈ S, ((WeightedPoisson.mean weight μ hμ
        (fun J => (gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) : ℂ))).re + ε) :=
      sum_le_sum hpoint
    _ = (∑ b ∈ S, WeightedPoisson.mean weight μ hμ
        (fun J => (gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) : ℂ))).re + S.card * ε := by
      rw [sum_add_distrib, ← Complex.re_sum]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add
      ((Complex.re_le_norm _).trans (shiftedRationalPoissonProfileSumLe weight μ hμ hr ht hL S s)) le_rfl

variable {c t : ℕ} (d : PartiallyActiveData c t)

def originalRationalKernelSum (r : ℕ) (s : ℤ) (X u : ℝ)
    (S : Finset ℕ) (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ b ∈ S, originalRealKernelMean d X u b
    (((r : ℝ) * b + s) / t) (g b)

def rationalModelKernelSum (r : ℕ) (s : ℤ) (X u : ℝ)
    (S : Finset ℕ) (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ b ∈ S, sourcesMean u (g b) *
    d.poissonMean X u
      (fun J => kernel (doubleWidth X) ((J : ℝ) - ((r : ℝ) * b + s) / t))

/-- Remainder removal is
summed over the actual source gaps before estimation. The profile term
costs 3*t*L, independently of card S, of r, and of the fixed signed shift.
For original collisions use s=0; mixed cut corrections use the verified
shift s=-(δζ-δξ). Arbitrary bounded weights retain all source cross terms.
-/
theorem originalRationalKernelFiniteError {X u M A ε : ℝ}
    {r : ℕ} (hr : 0 < r) (s : ℤ)
    (hu : 0 < u) (hS₀ : ∀ p ∈ d.factors.S₀, p ≤ P X)
    (hA : 0 ≤ A) (hL : 1 ≤ doubleWidth X)
    (S : Finset ℕ) (g : ℕ → ℕ → ℂ)
    (hgap : ∀ b ∈ S, b ≤ H X) (hg : ∀ b ∈ S, ∀ n, ‖g b n‖ ≤ 1)
    (hK : ∀ x : ℝ, ‖kernel (doubleWidth X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ d.remainderWidth X →
      ‖kernel (doubleWidth X) (x + δ) - kernel (doubleWidth X) x‖ ≤ A * gridProfile (doubleWidth X) x)
    (hProfile : ∀ b ∈ S,
      ‖middleRealProfileMean d X u (doubleWidth X) b (((r : ℝ) * b + s) / t) -
        d.poissonMean X u
          (fun J => (gridProfile (doubleWidth X)
            ((J : ℝ) - ((r : ℝ) * b + s) / t) : ℂ))‖ ≤ ε)
    (hModel : ∀ b ∈ S,
      ‖middleRealKernelMean d X u b (((r : ℝ) * b + s) / t) (g b) -
        sourcesMean u (g b) *
          d.poissonMean X u
            (fun J => kernel (doubleWidth X) ((J : ℝ) - ((r : ℝ) * b + s) / t))‖ ≤ M * ε) :
    ‖originalRationalKernelSum d r s X u S g -
      rationalModelKernelSum d r s X u S g‖ ≤
      A * (3 * (t : ℝ) * doubleWidth X + S.card * ε) +
        2 * M * S.card * LambertDigits.Additive.Model.globalOmegaException X u + S.card * (M * ε) := by
  have hProf := shiftedRationalSourceProfileSumLe Fin.val (d.middleMean X u)
    (d.middleMean_nonneg X u) hr d.one_le_t hL S s
    (fun b => middleRealProfileMean d X u (doubleWidth X) b
      (((r : ℝ) * b + s) / t)) hProfile
  have hpoint (b : ℕ) (hb : b ∈ S) :
      ‖originalRealKernelMean d X u b (((r : ℝ) * b + s) / t) (g b) -
        sourcesMean u (g b) *
          d.poissonMean X u
            (fun J => kernel (doubleWidth X) ((J : ℝ) - ((r : ℝ) * b + s) / t))‖ ≤
      A * (middleRealProfileMean d X u (doubleWidth X) b
        (((r : ℝ) * b + s) / t)).re +
          2 * M * LambertDigits.Additive.Model.globalOmegaException X u + M * ε :=
    (norm_sub_le_norm_sub_add_norm_sub _
      (middleRealKernelMean d X u b (((r : ℝ) * b + s) / t) (g b)) _).trans
      (add_le_add (originalRealKernelRemainderBound d hu hS₀ (hgap b hb) hA
        (((r : ℝ) * b + s) / t) (g b) (hg b hb) hK hshift) (hModel b hb))
  unfold originalRationalKernelSum rationalModelKernelSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ S,
        ‖originalRealKernelMean d X u b (((r : ℝ) * b + s) / t) (g b) -
          sourcesMean u (g b) *
            d.poissonMean X u
              (fun J => kernel (doubleWidth X) ((J : ℝ) - ((r : ℝ) * b + s) / t))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ b ∈ S, (A * (middleRealProfileMean d X u (doubleWidth X) b
        (((r : ℝ) * b + s) / t)).re +
          2 * M * LambertDigits.Additive.Model.globalOmegaException X u + M * ε) := sum_le_sum hpoint
    _ = A * (∑ b ∈ S, (middleRealProfileMean d X u (doubleWidth X) b
        (((r : ℝ) * b + s) / t)).re) +
          2 * M * S.card * LambertDigits.Additive.Model.globalOmegaException X u + S.card * (M * ε) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hProf hA) le_rfl) le_rfl

end LambertDigits.NumberFields.Binary.Law.Doubled
