import LambertDigits.Partial.OriginalRealKernel
import LambertDigits.Partial.WeightedKernel

/-!
# Summed original kernels on a rational, translated target grid

The original rational slope and source exponent are retained. The first three proofs specialize the established
WeightedKernel algebra to natural source gaps and allow a fixed signed shift.
The fourth proof adapts the finite comparison from ActiveLowTransfer.
No original collision or excess estimate is assumed.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped BigOperators Topology Classical

namespace LambertDigits.Partial

/-- Paper: thm:res-partial (Theorem 3.19(ii)), translated rational
source-grid profile. A fixed local-height correction changes only the
integer centre t*J-s.
-/
theorem shiftedRationalProfileSumLe {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {L : ℝ} (hL : 1 ≤ L) (S : Finset ℕ) (s : ℤ) (J : ℤ) :
    (∑ b ∈ S, gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t)) ≤
      3 * (t : ℝ) * L := by
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hwidth : 1 ≤ (t : ℝ) * L := by nlinarith
  have hscale (x : ℝ) :
      gridProfile L (x / t) = gridProfile ((t : ℝ) * L) x := by
    unfold gridProfile inverseSquareProfile
    rw [abs_div, abs_of_pos htR, div_div]
  have hpoint (b : ℕ) :
      gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) =
        gridProfile ((t : ℝ) * L) (((t : ℤ) * J - s - (r : ℤ) * b : ℤ) : ℝ) := by
    rw [show (J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t =
      ((t : ℝ) * J - (s : ℝ) - (r : ℝ) * b) / t by field_simp <;> ring]
    rw [hscale]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  calc
    _ = ∑ b ∈ S,
        gridProfile ((t : ℝ) * L) (((t : ℤ) * J - s - (r : ℤ) * b : ℤ) : ℝ) := by
      apply sum_congr rfl
      intro b hb
      exact hpoint b
    _ = ∑ z ∈ S.image (fun b : ℕ => (r : ℤ) * (b : ℤ)),
        gridProfile ((t : ℝ) * L) (((t : ℤ) * J - s - z : ℤ) : ℝ) := by
      rw [sum_image]
      intro a ha b hb hab
      have habZ : (a : ℤ) = (b : ℤ) := mul_left_cancel₀ hrZ hab
      exact_mod_cast habZ
    _ ≤ 3 * ((t : ℝ) * L) :=
      gridProfile_finset_sum_le hwidth _ ((t : ℤ) * J - s)
    _ = _ := by ring

/-- Paper: prop:res-collision-upper (Proposition 3.4), the common
two-Poisson profile is summed before estimating the source remainder.
The mean is arbitrary and nonnegative, including every active mean. -/
theorem shiftedRationalPoissonProfileSumLe {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 1 ≤ L) (S : Finset ℕ) (s : ℤ) :
    ‖∑ b ∈ S, poissonDifferenceMean μ
      (fun J => (gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) : ℂ))‖ ≤
      3 * (t : ℝ) * L := by
  have hLp : 0 < L := by linarith
  apply norm_sum_poisson_difference_mean_le hμ S _ (fun _ => 1)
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

/-- Paper: prop:res-collision-upper (Proposition 3.4), source-envelope
summation after the genuine per-gap coupling. Only the coupling error
receives the gap count; the profile contribution costs `3*t*L`. -/
theorem shiftedRationalSourceProfileSumLe {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {μ L ε : ℝ} (hμ : 0 ≤ μ) (hL : 1 ≤ L) (S : Finset ℕ) (s : ℤ) (A : ℕ → ℂ)
    (hTest : ∀ b ∈ S, ‖A b - poissonDifferenceMean μ
      (fun J => (gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) : ℂ))‖ ≤ ε) :
    (∑ b ∈ S, (A b).re) ≤ 3 * (t : ℝ) * L + S.card * ε := by
  have hpoint (b : ℕ) (hb : b ∈ S) : (A b).re ≤
      (poissonDifferenceMean μ
        (fun J => (gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) : ℂ))).re + ε := by
    have hh := (Complex.re_le_norm _).trans (hTest b hb)
    rw [Complex.sub_re] at hh
    linarith
  calc
    _ ≤ ∑ b ∈ S, ((poissonDifferenceMean μ
        (fun J => (gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) : ℂ))).re + ε) :=
      sum_le_sum hpoint
    _ = (∑ b ∈ S, poissonDifferenceMean μ
        (fun J => (gridProfile L ((J : ℝ) - ((r : ℝ) * b + (s : ℝ)) / t) : ℂ))).re + S.card * ε := by
      rw [sum_add_distrib, ← Complex.re_sum]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add
      ((Complex.re_le_norm _).trans (shiftedRationalPoissonProfileSumLe hr ht hμ hL S s)) le_rfl

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

def originalRationalKernelSum (r : ℕ) (s : ℤ) (X u : ℝ)
    (S : Finset ℕ) (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ b ∈ S, originalRealKernelMean d X u b
    (((r : ℝ) * b + s) / t) (g b)

def rationalModelKernelSum (r : ℕ) (s : ℤ) (X u : ℝ)
    (S : Finset ℕ) (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ b ∈ S, sourcesMean u (g b) *
    poissonDifferenceMean (activeTwoMean d.factors.P₀ X u)
      (fun J => kernel (L₀ X) ((J : ℝ) - ((r : ℝ) * b + s) / t))

/-- Paper: thm:res-partial (Theorem 3.19(ii)). Remainder removal is
summed over the actual source gaps before estimation. The profile term
costs 3*t*L, independently of card S, of r, and of the fixed signed shift.
For original collisions use s=0; mixed cut corrections use the verified
shift s=-(δζ-δξ). Arbitrary bounded weights retain all source cross terms.
-/
theorem originalRationalKernelFiniteError {X u M A ε : ℝ}
    {r : ℕ} (hr : 0 < r) (s : ℤ)
    (hu : 0 < u) (hS₀ : ∀ p ∈ d.factors.S₀, p ≤ P X)
    (hA : 0 ≤ A) (hL : 1 ≤ L₀ X)
    (S : Finset ℕ) (g : ℕ → ℕ → ℂ)
    (hgap : ∀ b ∈ S, b ≤ H X) (hg : ∀ b ∈ S, ∀ n, ‖g b n‖ ≤ 1)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ d.remainderWidth X →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x)
    (hProfile : ∀ b ∈ S,
      ‖middleRealProfileMean d X u (L₀ X) b (((r : ℝ) * b + s) / t) -
        poissonDifferenceMean (activeTwoMean d.factors.P₀ X u)
          (fun J => (gridProfile (L₀ X)
            ((J : ℝ) - ((r : ℝ) * b + s) / t) : ℂ))‖ ≤ ε)
    (hModel : ∀ b ∈ S,
      ‖middleRealKernelMean d X u b (((r : ℝ) * b + s) / t) (g b) -
        sourcesMean u (g b) *
          poissonDifferenceMean (activeTwoMean d.factors.P₀ X u)
            (fun J => kernel (L₀ X) ((J : ℝ) - ((r : ℝ) * b + s) / t))‖ ≤ M * ε) :
    ‖originalRationalKernelSum d r s X u S g -
      rationalModelKernelSum d r s X u S g‖ ≤
      A * (3 * (t : ℝ) * L₀ X + S.card * ε) +
        2 * M * S.card * LambertDigits.Additive.Model.globalOmegaException X u + S.card * (M * ε) := by
  have hProf := shiftedRationalSourceProfileSumLe hr d.one_le_t
    (active_two_mean_nonneg d.factors.P₀ X u) hL S s
    (fun b => middleRealProfileMean d X u (L₀ X) b
      (((r : ℝ) * b + s) / t)) hProfile
  have hpoint (b : ℕ) (hb : b ∈ S) :
      ‖originalRealKernelMean d X u b (((r : ℝ) * b + s) / t) (g b) -
        sourcesMean u (g b) *
          poissonDifferenceMean (activeTwoMean d.factors.P₀ X u)
            (fun J => kernel (L₀ X) ((J : ℝ) - ((r : ℝ) * b + s) / t))‖ ≤
      A * (middleRealProfileMean d X u (L₀ X) b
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
            poissonDifferenceMean (activeTwoMean d.factors.P₀ X u)
              (fun J => kernel (L₀ X) ((J : ℝ) - ((r : ℝ) * b + s) / t))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ b ∈ S, (A * (middleRealProfileMean d X u (L₀ X) b
        (((r : ℝ) * b + s) / t)).re +
          2 * M * LambertDigits.Additive.Model.globalOmegaException X u + M * ε) := sum_le_sum hpoint
    _ = A * (∑ b ∈ S, (middleRealProfileMean d X u (L₀ X) b
        (((r : ℝ) * b + s) / t)).re) +
          2 * M * S.card * LambertDigits.Additive.Model.globalOmegaException X u + S.card * (M * ε) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hProf hA) le_rfl) le_rfl

end LambertDigits.Partial
