import LambertDigits.Collision.PoissonWeights
import LambertDigits.Collision.KernelLattice
import LambertDigits.Collision.LowFrequencyModel

/-!
# Rational collision grids and their absolute Poisson weights

The original source defect uses the slope `r / t`. Multiplication by
`t` sends its integer Poisson centre to `t * J`; multiplication by the
positive integer `r` is injective on the signed gap set. Thus the proved
integer-grid estimates control all finite sets of original source gaps.
The bounds below are independent of the number of gaps and of the
nonnegative Poisson mean, so they also apply to the actual active mean.
-/

noncomputable section
open Finset LambertDigits.Collision
open scoped BigOperators Classical

namespace LambertDigits.Partial

/-- Paper: prop:res-collision-upper (Proposition 3.4), the profile bound
in its common proof for thm:res-partial (Theorem 3.19(ii)). The original
rational slope and every finite signed gap set are retained.
-/
theorem rationalGridProfileSumLe {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {L : ℝ} (hL : 1 ≤ L) (S : Finset ℤ) (J : ℤ) :
    (∑ b ∈ S, gridProfile L ((J : ℝ) - (r : ℝ) * b / t)) ≤
      3 * (t : ℝ) * L := by
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hwidth : 1 ≤ (t : ℝ) * L := by nlinarith
  have hscale (x : ℝ) :
      gridProfile L (x / t) = gridProfile ((t : ℝ) * L) x := by
    unfold gridProfile inverseSquareProfile
    rw [abs_div, abs_of_pos htR, div_div]
  have hpoint (b : ℤ) :
      gridProfile L ((J : ℝ) - (r : ℝ) * b / t) =
        gridProfile ((t : ℝ) * L) (((t : ℤ) * J - (r : ℤ) * b : ℤ) : ℝ) := by
    rw [show (J : ℝ) - (r : ℝ) * b / t =
      ((t : ℝ) * J - (r : ℝ) * b) / t by field_simp]
    rw [hscale]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  calc
    _ = ∑ b ∈ S,
        gridProfile ((t : ℝ) * L) (((t : ℤ) * J - (r : ℤ) * b : ℤ) : ℝ) := by
      apply sum_congr rfl
      intro b hb
      exact hpoint b
    _ = ∑ z ∈ S.image (fun b => (r : ℤ) * b),
        gridProfile ((t : ℝ) * L) (((t : ℤ) * J - z : ℤ) : ℝ) := by
      rw [sum_image]
      intro a ha b hb hab
      exact mul_left_cancel₀ hrZ hab
    _ ≤ 3 * ((t : ℝ) * L) :=
      gridProfile_finset_sum_le hwidth _ ((t : ℤ) * J)
    _ = _ := by ring

/-- Paper: prop:res-collision-upper (Proposition 3.4), the common
two-Poisson profile is summed before estimating the source remainder.
The mean is arbitrary and nonnegative, including every active mean. -/
theorem rationalPoissonProfileSumLe {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 1 ≤ L) (S : Finset ℤ) :
    ‖∑ b ∈ S, poissonDifferenceMean μ
      (fun J => (gridProfile L ((J : ℝ) - (r : ℝ) * b / t) : ℂ))‖ ≤
      3 * (t : ℝ) * L := by
  have hLp : 0 < L := by linarith
  apply norm_sum_poisson_difference_mean_le hμ S _ (fun _ => 1)
  · intro b hb J
    exact norm_profile_le_one hLp _
  · intro J
    calc
      _ ≤ ∑ b ∈ S,
          ‖(gridProfile L ((J : ℝ) - (r : ℝ) * b / t) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ b ∈ S, gridProfile L ((J : ℝ) - (r : ℝ) * b / t) := by
        apply sum_congr rfl
        intro b hb
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (gridProfile_nonneg L _)]
      _ ≤ _ := rationalGridProfileSumLe hr ht hL S J

/-- Paper: prop:res-collision-upper (Proposition 3.4), source-envelope
summation after the genuine per-gap coupling. Only the coupling error
receives the gap count; the profile contribution costs `3*t*L`. -/
theorem rationalSourceProfileSumLe {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {μ L ε : ℝ} (hμ : 0 ≤ μ) (hL : 1 ≤ L) (S : Finset ℤ) (A : ℤ → ℂ)
    (hTest : ∀ b ∈ S, ‖A b - poissonDifferenceMean μ
      (fun J => (gridProfile L ((J : ℝ) - (r : ℝ) * b / t) : ℂ))‖ ≤ ε) :
    (∑ b ∈ S, (A b).re) ≤ 3 * (t : ℝ) * L + S.card * ε := by
  have hpoint (b : ℤ) (hb : b ∈ S) : (A b).re ≤
      (poissonDifferenceMean μ
        (fun J => (gridProfile L ((J : ℝ) - (r : ℝ) * b / t) : ℂ))).re + ε := by
    have hh := (Complex.re_le_norm _).trans (hTest b hb)
    rw [Complex.sub_re] at hh
    linarith
  calc
    _ ≤ ∑ b ∈ S, ((poissonDifferenceMean μ
        (fun J => (gridProfile L ((J : ℝ) - (r : ℝ) * b / t) : ℂ))).re + ε) :=
      sum_le_sum hpoint
    _ = (∑ b ∈ S, poissonDifferenceMean μ
        (fun J => (gridProfile L ((J : ℝ) - (r : ℝ) * b / t) : ℂ))).re + S.card * ε := by
      rw [sum_add_distrib, ← Complex.re_sum]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add
      ((Complex.re_le_norm _).trans (rationalPoissonProfileSumLe hr ht hμ hL S)) le_rfl

/-- Paper: prop:res-collision-upper (Proposition 3.4), a uniform absolute
kernel mass on the original rational grid, for every signed finite gap
set. The constant precedes both positive integer slope parameters. -/
theorem rationalKernelNormSumBound :
    ∃ C : ℝ, 0 < C ∧ ∀ r t : ℕ, 0 < r → 0 < t →
      ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℤ, ∀ J : ℤ,
        (∑ b ∈ S, ‖kernel L ((J : ℝ) - (r : ℝ) * b / t)‖) ≤ (t : ℝ) * C := by
  obtain ⟨C, hC, hdecay⟩ := kernel_polynomial_decay 2
  refine ⟨3 * C, by positivity, ?_⟩
  intro r t hr ht L hL S J
  have hLp : 0 < L := by linarith
  calc
    _ ≤ ∑ b ∈ S, (C / L) * gridProfile L ((J : ℝ) - (r : ℝ) * b / t) := by
      apply sum_le_sum
      intro b hb
      simpa only [gridProfile, inverseSquareProfile, div_eq_mul_inv, one_mul] using
        hdecay L hLp ((J : ℝ) - (r : ℝ) * b / t)
    _ = (C / L) * ∑ b ∈ S, gridProfile L ((J : ℝ) - (r : ℝ) * b / t) := by
      rw [mul_sum]
    _ ≤ (C / L) * (3 * (t : ℝ) * L) :=
      mul_le_mul_of_nonneg_left (rationalGridProfileSumLe hr ht hL S J) (by positivity)
    _ = _ := by field_simp

/-- Paper: prop:res-collision-upper (Proposition 3.4), the common
collision proof's absolute weight bound for thm:res-partial
(Theorem 3.19(ii)). It is uniform in every nonnegative active Poisson
mean and in every finite signed source-gap set.
-/
theorem rationalPoissonKernelWeightsBound :
    ∃ C : ℝ, 0 < C ∧ ∀ r t : ℕ, 0 < r → 0 < t →
      ∀ μ : ℝ, 0 ≤ μ → ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℤ,
        (∑ b ∈ S, ‖poissonDifferenceMean μ
          (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))‖) ≤ (t : ℝ) * C := by
  obtain ⟨C, hC, hgrid⟩ := rationalKernelNormSumBound
  obtain ⟨C₀, _hC₀, hpoint⟩ := kernel_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro r t hr ht μ hμ L hL S
  have hLp : 0 < L := by linarith
  apply sum_norm_poisson_difference_mean_le hμ S _ (fun _ => C₀ / L)
  · intro b hb J
    exact hpoint L hLp _
  · intro J
    exact hgrid r t hr ht L hL S J

/-- Paper: prop:res-collision-upper (Proposition 3.4), fixed periodic
mark/phase approximation is paid after the rational kernel weights are
summed. Its error has no factor equal to the number of source gaps. -/
theorem rationalWeightedKernelError :
    ∃ C : ℝ, 0 < C ∧ ∀ r t : ℕ, 0 < r → 0 < t →
      ∀ μ : ℝ, 0 ≤ μ → ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℤ,
      ∀ A B : ℤ → ℂ, ∀ ε : ℝ, 0 ≤ ε →
        (∀ b ∈ S, ‖A b - B b‖ ≤ ε) →
        ‖(∑ b ∈ S, A b * poissonDifferenceMean μ
            (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))) -
          (∑ b ∈ S, B b * poissonDifferenceMean μ
            (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t)))‖ ≤
          ε * ((t : ℝ) * C) := by
  obtain ⟨C, hC, hweights⟩ := rationalPoissonKernelWeightsBound
  refine ⟨C, hC, ?_⟩
  intro r t hr ht μ hμ L hL S A B ε hε hAB
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ S, ‖A b * poissonDifferenceMean μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t)) -
      B b * poissonDifferenceMean μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ S, ε * ‖poissonDifferenceMean μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))‖ := by
      apply sum_le_sum
      intro b hb
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hAB b hb) (norm_nonneg _)
    _ = ε * ∑ b ∈ S, ‖poissonDifferenceMean μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))‖ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hweights r t hr ht μ hμ L hL S) hε

/-- Paper: prop:res-collision-upper (Proposition 3.4), the exact lattice
factor `t/(r*q)` in the common proof for thm:res-partial
(Theorem 3.19(ii)), with its original rational slope.
-/
theorem rationalKernelResidueSum {r t q : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < q) {L : ℝ}
    (hL : 2 * ((r : ℝ) * q / t) ≤ L) (J b : ℤ) :
    (∑' k : ℤ, kernel L ((J : ℝ) - (r : ℝ) * ((b : ℝ) + (q : ℝ) * k) / t)) =
      (t : ℂ) / ((r : ℂ) * q) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hstep : (0 : ℝ) < (r : ℝ) * q / t := by positivity
  have he (k : ℤ) :
      (J : ℝ) - (r : ℝ) * ((b : ℝ) + (q : ℝ) * k) / t =
        ((J : ℝ) - (r : ℝ) * b / t) - ((r : ℝ) * q / t) * k := by ring
  simp_rw [he]
  rw [kernel_poisson_step_sub hstep hL]
  push_cast
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

end LambertDigits.Partial

#print axioms LambertDigits.Partial.rationalGridProfileSumLe
#print axioms LambertDigits.Partial.rationalPoissonProfileSumLe
#print axioms LambertDigits.Partial.rationalSourceProfileSumLe
#print axioms LambertDigits.Partial.rationalKernelNormSumBound
#print axioms LambertDigits.Partial.rationalPoissonKernelWeightsBound
#print axioms LambertDigits.Partial.rationalWeightedKernelError
#print axioms LambertDigits.Partial.rationalKernelResidueSum
