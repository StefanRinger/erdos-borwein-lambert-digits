import LambertDigits.Foundations.Analytic.SignedOriginalKernel

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois LambertDigits.Partial
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:res-low-weighted (Equation C.12), the actual full
integer sum of absolute difference-Poisson kernel expectations is finite
and bounded independently of the nonnegative Poisson mean. -/
theorem signedPoissonKernelAbsoluteSumBound :
    ∃ C : ℝ, 0<C ∧ ∀ r t : ℕ, 0<r → 0<t →
      ∀ μ : ℝ, 0≤μ → ∀ L : ℝ, 1≤L →
        Summable (fun b : ℤ => ‖signedPoissonKernelWeight r t μ L b‖) ∧
        (∑' b : ℤ, ‖signedPoissonKernelWeight r t μ L b‖) ≤ (t:ℝ)*C := by
  obtain ⟨C,hC,hbound⟩ := rationalPoissonKernelWeightsBound
  refine ⟨C,hC,?_⟩
  intro r t hr ht μ hμ L hL
  have hnonneg : ∀ b : ℤ, 0≤‖signedPoissonKernelWeight r t μ L b‖ :=
    fun _ => norm_nonneg _
  have hfinite : ∀ S : Finset ℤ,
      (∑ b∈S, ‖signedPoissonKernelWeight r t μ L b‖)≤(t:ℝ)*C :=
    fun S => hbound r t hr ht μ hμ L hL S
  exact ⟨summable_of_sum_le hnonneg hfinite, Real.tsum_le_of_sum_le hnonneg hfinite⟩

/-- Paper: eq:res-low-weighted (Equation C.12), a common full
absolute weight bound on every original real source scale. -/
theorem activeOriginalPoissonWeightSumUniform {r t : ℕ} (hr : 0<r) (ht : 0<t) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (sqrt X) X,
        Summable (fun b : ℤ => ‖signedPoissonKernelWeight r t
          (activeTwoMean P₀ X u) (L₀ X) b‖) ∧
        (∑' b : ℤ, ‖signedPoissonKernelWeight r t
          (activeTwoMean P₀ X u) (L₀ X) b‖)≤C := by
  obtain ⟨C,hC,hbound⟩ := signedPoissonKernelAbsoluteSumBound
  refine ⟨(t:ℝ)*C, mul_pos (by exact_mod_cast ht) hC, ?_⟩
  filter_upwards [L₀_tendsto.eventually_ge_atTop 1] with X hL
  intro P₀ u hu
  exact hbound r t hr ht _ (active_two_mean_nonneg P₀ X u) _ hL

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.signedPoissonKernelAbsoluteSumBound
#print axioms LambertDigits.Foundations.Analytic.activeOriginalPoissonWeightSumUniform
