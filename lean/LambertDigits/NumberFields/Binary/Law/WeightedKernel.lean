import LambertDigits.NumberFields.Binary.Law.PoissonExpectation
import LambertDigits.Partial.WeightedKernel

/-! # Kernel envelopes for the complete weighted Poisson difference

all deterministic integer-grid estimates are reused.
Only their expectation is generalized to the actual weighted source.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law.WeightedPoisson
variable {ι : Type} [Fintype ι]

theorem norm_sum_mean_le (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {I : Type} (S : Finset I) (F : I → ℤ → ℂ) (M : I → ℝ)
    (hF : ∀ i ∈ S, ∀ j, ‖F i j‖ ≤ M i) {B : ℝ}
    (hB : ∀ j, ‖∑ i ∈ S, F i j‖ ≤ B) :
    ‖∑ i ∈ S, mean w μ hμ (F i)‖ ≤ B := by
  rw [← mean_finset_sum w μ hμ S F M hF]
  exact norm_mean_le w μ hμ _ hB

/-- Finite Jensen without a loss counting colors, coordinates or summands. -/
theorem sum_norm_mean_le (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {I : Type} (S : Finset I) (F : I → ℤ → ℂ) (M : I → ℝ)
    (hF : ∀ i ∈ S, ∀ j, ‖F i j‖ ≤ M i) {B : ℝ}
    (hB : ∀ j, (∑ i ∈ S, ‖F i j‖) ≤ B) :
    (∑ i ∈ S, ‖mean w μ hμ (F i)‖) ≤ B := by
  choose c hc he using fun i : I => Complex.exists_norm_eq_mul_self (mean w μ hμ (F i))
  have htest (i : I) (hi : i ∈ S) (j : ℤ) : ‖c i * F i j‖ ≤ M i := by
    rw [norm_mul, hc, one_mul]
    exact hF i hi j
  have hsum (j : ℤ) : ‖∑ i ∈ S, c i * F i j‖ ≤ B := by
    calc
      _ ≤ ∑ i ∈ S, ‖c i * F i j‖ := norm_sum_le _ _
      _ = ∑ i ∈ S, ‖F i j‖ := by simp only [norm_mul, hc, one_mul]
      _ ≤ _ := hB j
  have hh := norm_sum_mean_le w μ hμ S (fun i j => c i * F i j) M htest hsum
  simp_rw [mean_const_mul] at hh
  have hs : (∑ i ∈ S, c i * mean w μ hμ (F i)) =
      ((∑ i ∈ S, ‖mean w μ hμ (F i)‖ : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl (fun i _ => (he i).symm)
  rw [hs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))] at hh
  exact hh

/-- The absolute kernel mass remains uniformly bounded for the full law. -/
theorem kernelWeightsBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i),
      ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℕ,
        (∑ b ∈ S, ‖mean w μ hμ (fun J => kernel L ((J : ℝ) - (b : ℝ)))‖) ≤ C := by
  obtain ⟨C, hC, hk⟩ := kernel_nat_finset_norm_bound
  obtain ⟨C₀, _, hpoint⟩ := kernel_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro w μ hμ L hL S
  apply sum_norm_mean_le w μ hμ S _ (fun _ => C₀ / L)
  · intro b hb J
    exact hpoint L (lt_of_lt_of_le zero_lt_one hL) _
  · intro J
    simpa only [Int.cast_sub, Int.cast_natCast] using hk L hL S J

/-- Summing the source envelope before expectation costs `3 L`. -/
theorem normProfileSumLe (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {L : ℝ} (hL : 1 ≤ L) (S : Finset ℕ) :
    ‖∑ b ∈ S, mean w μ hμ
      (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - b)))‖ ≤ 3 * L := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  apply norm_sum_mean_le w μ hμ S _ (fun _ => 1)
  · intro b hb j
    exact norm_profile_le_one hLp _
  · intro j
    calc
      _ ≤ ∑ b ∈ S, ‖Complex.ofReal (gridProfile L ((j : ℝ) - b))‖ := norm_sum_le _ _
      _ = ∑ b ∈ S, gridProfile L ((j : ℝ) - b) := by
        apply sum_congr rfl
        intro b _
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gridProfile_nonneg L _)]
      _ ≤ 3 * L := by
        simpa only [Int.cast_sub, Int.cast_natCast] using gridProfile_nat_finset_sum_le hL S j

/-- The source envelope is transferred with only the small coupling error
multiplied by the number of source gaps. -/
theorem profileSourceSumLe (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {L ε : ℝ} (hL : 1 ≤ L) (S : Finset ℕ) (A : ℕ → ℂ)
    (hA : ∀ q ∈ S, ‖A q - mean w μ hμ
      (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))‖ ≤ ε) :
    (∑ q ∈ S, (A q).re) ≤ 3 * L + S.card * ε := by
  have hp := normProfileSumLe w μ hμ hL S
  have hpoint (q : ℕ) (hq : q ∈ S) : (A q).re ≤
      (mean w μ hμ (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))).re + ε := by
    have hh := (Complex.re_le_norm _).trans (hA q hq)
    rw [Complex.sub_re] at hh
    linarith
  calc
    _ ≤ ∑ q ∈ S, ((mean w μ hμ
        (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))).re + ε) :=
      sum_le_sum hpoint
    _ = (∑ q ∈ S, mean w μ hμ
        (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))).re + S.card * ε := by
      rw [sum_add_distrib, ← Complex.re_sum]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add ((Complex.re_le_norm _).trans hp) le_rfl

/-- The original rational collision grid keeps its exact `3 t L` bound. -/
theorem rationalProfileSumLe (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {r t : ℕ} (hr : 0 < r) (ht : 0 < t) {L : ℝ} (hL : 1 ≤ L) (S : Finset ℤ) :
    ‖∑ b ∈ S, mean w μ hμ
      (fun J => (gridProfile L ((J : ℝ) - (r : ℝ) * b / t) : ℂ))‖ ≤
      3 * (t : ℝ) * L := by
  apply norm_sum_mean_le w μ hμ S _ (fun _ => 1)
  · intro b hb J
    exact norm_profile_le_one (lt_of_lt_of_le zero_lt_one hL) _
  · intro J
    calc
      _ ≤ ∑ b ∈ S, ‖(gridProfile L ((J : ℝ) - (r : ℝ) * b / t) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ b ∈ S, gridProfile L ((J : ℝ) - (r : ℝ) * b / t) := by
        apply sum_congr rfl
        intro b _
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gridProfile_nonneg L _)]
      _ ≤ _ := LambertDigits.Partial.rationalGridProfileSumLe hr ht hL S J

/-- The rational-grid absolute mass bound is independent of every class mean. -/
theorem rationalKernelWeightsBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i),
      ∀ r t : ℕ, 0 < r → 0 < t → ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℤ,
        (∑ b ∈ S, ‖mean w μ hμ
          (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))‖) ≤ (t : ℝ) * C := by
  obtain ⟨C, hC, hgrid⟩ := LambertDigits.Partial.rationalKernelNormSumBound
  obtain ⟨C₀, _, hpoint⟩ := kernel_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro w μ hμ r t hr ht L hL S
  apply sum_norm_mean_le w μ hμ S _ (fun _ => C₀ / L)
  · intro b hb J
    exact hpoint L (lt_of_lt_of_le zero_lt_one hL) _
  · intro J
    exact hgrid r t hr ht L hL S J

#print axioms sum_norm_mean_le
#print axioms rationalProfileSumLe
#print axioms rationalKernelWeightsBound
end LambertDigits.NumberFields.Binary.Law.WeightedPoisson
