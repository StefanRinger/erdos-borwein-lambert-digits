import LambertDigits.Collision.PoissonWeights

/-! # Single-Poisson kernel means for the two-frequency argument -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
single-Poisson expectation used after the unconditional two-site coupling. -/
def singlePoissonMean (μ : ℝ) (F : ℕ → ℂ) : ℂ :=
  ∑' z : ℕ, (PaperParameter.poissonMass μ z : ℂ) * F z

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the coefficient
`p_k` in the ordered, truncated double Poisson sum. -/
def singlePoissonKernelMass (μ L : ℝ) (k : ℕ) : ℂ :=
  singlePoissonMean μ (fun z => kernel L ((z : ℝ)-(k : ℝ)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), bounded tests
are summable under the true single-Poisson probability law. -/
theorem singlePoissonMeanSummable {μ : ℝ} (hμ : 0≤μ)
    (F : ℕ → ℂ) {M : ℝ} (hF : ∀z, ‖F z‖≤M) :
    Summable (fun z => (PaperParameter.poissonMass μ z : ℂ)*F z) :=
  complex_mean_summable (poissonDistribution μ hμ) F hF

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), expectation
preserves a uniform bound without any independence assumption on sources. -/
theorem singlePoissonMeanNormLe {μ : ℝ} (hμ : 0≤μ)
    (F : ℕ → ℂ) {M : ℝ} (hF : ∀z, ‖F z‖≤M) :
    ‖singlePoissonMean μ F‖≤M :=
  norm_complex_mean_le (poissonDistribution μ hμ) F hF

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), finite sums
are moved through the single-Poisson mean only after summability is proved. -/
theorem singlePoissonMeanFinsetSum {μ : ℝ} (hμ : 0≤μ)
    {I : Type*} (S : Finset I) (F : I → ℕ → ℂ) (M : I → ℝ)
    (hF : ∀i∈S, ∀z, ‖F i z‖≤M i) :
    singlePoissonMean μ (fun z => ∑i∈S,F i z) =
      ∑i∈S,singlePoissonMean μ (F i) := by
  unfold singlePoissonMean
  simp_rw [mul_sum]
  exact Summable.tsum_finsetSum (fun i hi => singlePoissonMeanSummable hμ (F i) (hF i hi))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), multiplication
by a fixed complex coefficient commutes with the literal expectation. -/
theorem singlePoissonMeanConstMul (μ : ℝ) (c : ℂ) (F : ℕ → ℂ) :
    singlePoissonMean μ (fun z => c*F z)=c*singlePoissonMean μ F := by
  unfold singlePoissonMean
  simp_rw [mul_left_comm _ c]
  exact tsum_mul_left

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), an absolute
lattice bound is retained after averaging, independently of the cutoff. -/
theorem singlePoissonNormSumLe {μ : ℝ} (hμ : 0≤μ)
    {I : Type*} (S : Finset I) (F : I → ℕ → ℂ) (M : I → ℝ)
    (hF : ∀i∈S, ∀z, ‖F i z‖≤M i) {B : ℝ}
    (hB : ∀z, (∑i∈S,‖F i z‖)≤B) :
    (∑i∈S,‖singlePoissonMean μ (F i)‖)≤B := by
  choose c hc he using fun i : I =>
    Complex.exists_norm_eq_mul_self (singlePoissonMean μ (F i))
  have htest (i : I) (hi : i∈S) (z : ℕ) : ‖c i*F i z‖≤M i := by
    rw [norm_mul,hc,one_mul]
    exact hF i hi z
  have hsum (z : ℕ) : ‖∑i∈S,c i*F i z‖≤B := by
    calc
      _ ≤ ∑i∈S,‖c i*F i z‖ := norm_sum_le _ _
      _ = ∑i∈S,‖F i z‖ := by simp only [norm_mul,hc,one_mul]
      _ ≤ B := hB z
  have hh := singlePoissonMeanNormLe hμ (fun z => ∑i∈S,c i*F i z) hsum
  rw [singlePoissonMeanFinsetSum hμ S _ M htest] at hh
  simp_rw [singlePoissonMeanConstMul] at hh
  have hs : (∑i∈S,c i*singlePoissonMean μ (F i)) =
      ((∑i∈S,‖singlePoissonMean μ (F i)‖ : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl (fun i hi => (he i).symm)
  rw [hs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))] at hh
  exact hh

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), uniformly
bounded absolute mass of the actual coefficients `p_k`. -/
theorem singlePoissonKernelNormSumBound :
    ∃ B : ℝ, 0<B ∧ ∀μ : ℝ, 0≤μ → ∀L : ℝ, 1≤L → ∀S : Finset ℕ,
      (∑k∈S,‖singlePoissonKernelMass μ L k‖)≤B := by
  obtain ⟨B,hB,hgrid⟩ := kernel_nat_finset_norm_bound
  obtain ⟨C,hC,hkernel⟩ := kernel_uniform_bound
  refine ⟨B,hB,?_⟩
  intro μ hμ L hL S
  apply singlePoissonNormSumLe hμ S _ (fun _ => C/L)
  · intro k hk z
    exact hkernel L (lt_of_lt_of_le zero_lt_one hL) _
  · intro z
    simpa only [Int.cast_sub,Int.cast_natCast] using hgrid L hL S (z : ℤ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), maximal
Poisson atoms convolved with the absolute kernel lattice give the required
`μ^(-1/2)` bound, even though the kernel coefficients need not be positive. -/
theorem singlePoissonKernelMaxBound :
    ∃ B : ℝ, 0<B ∧ ∀μ : ℝ, 2≤μ → ∀L : ℝ, 1≤L → ∀k : ℕ,
      ‖singlePoissonKernelMass μ L k‖≤B/Real.sqrt μ := by
  obtain ⟨C,hC,hgrid⟩ := kernel_nat_lattice_norm_bound
  refine ⟨2*C,by positivity,?_⟩
  intro μ hμ L hL k
  obtain ⟨hs,ht⟩ := hgrid L hL (k : ℤ)
  have he (z : ℕ) : kernel L ((z : ℝ)-(k : ℝ)) =
      kernel L (((k : ℤ)-(z : ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [show (z : ℝ)-(k : ℝ) = -((k : ℝ)-(z : ℝ)) by ring,kernel_even]
  have hh : ‖singlePoissonKernelMass μ L k‖≤
      (2/Real.sqrt μ)*(∑'z : ℕ,‖kernel L (((k : ℤ)-(z : ℤ) : ℤ) : ℝ)‖) := by
    apply tsum_of_norm_bounded (hs.hasSum.mul_left (2/Real.sqrt μ))
    intro z
    dsimp only
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (poisson_mass_nonneg (by linarith : 0≤μ) z),he]
    exact mul_le_mul_of_nonneg_right (poisson_mass_le_two_div_sqrt hμ z) (norm_nonneg _)
  exact hh.trans (by
    calc
      _ ≤ (2/Real.sqrt μ)*C := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (2*C)/Real.sqrt μ := by ring)

end LambertDigits.Additive
