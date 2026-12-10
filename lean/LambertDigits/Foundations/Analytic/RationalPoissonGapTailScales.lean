import LambertDigits.Foundations.Analytic.RationalPoissonGapTail
import LambertDigits.NumberFields.Galois.LowFrequencyModel

/-! # Uniform rational Poisson kernel tails on the actual real source scales

The exact the corresponding statement bound is applied to the printed H and L0 and then to
the actual active prime-window mean, uniformly over sqrt(X)≤u≤X.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), the printed absolute
expectation tail tends to zero uniformly over every admissible active mean. -/
theorem rationalPoissonGapTailUniform {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 * lambda X →
      (∑' b : ℤ, if H X < b.natAbs then
        ‖poissonDifferenceMean μ
          (fun J => kernel (L₀ X) ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := rationalPoissonGapTailBound hr ht
  have hsmall : Tendsto (fun X => (2 : ℝ) / lambda X ^ (3 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp lambda_tendsto)
  have hlimit : Tendsto
      (fun X => C * (2 / lambda X ^ (3 : ℕ) + L₀ X / (H X : ℝ))) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hsmall.add L₀_div_H_tendsto).const_mul C
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    L₀_tendsto.eventually_ge_atTop 1,
    hlimit.eventually (ge_mem_nhds hε)] with X hlam hL htotal
  intro μ hμ hμup
  have hlam0 : 0 < lambda X := by linarith
  have hHlow : lambda X ^ (2 : ℕ) ≤ (H X : ℝ) := Nat.le_ceil _
  have hHone : 1 ≤ H X := by
    exact_mod_cast ((one_le_pow₀ hlam : (1 : ℝ) ≤ lambda X ^ (2 : ℕ)).trans hHlow)
  have hHsq : lambda X ^ (4 : ℕ) ≤ (H X : ℝ)^2 := by
    calc
      _ = (lambda X ^ (2 : ℕ))^2 := by ring
      _ ≤ _ := by gcongr
  have hratio : μ / (H X : ℝ)^2 ≤ 2 / lambda X ^ (3 : ℕ) := by
    calc
      _ ≤ μ / lambda X ^ (4 : ℕ) :=
        div_le_div_of_nonneg_left hμ (pow_pos hlam0 4) hHsq
      _ ≤ (2 * lambda X) / lambda X ^ (4 : ℕ) :=
        div_le_div_of_nonneg_right hμup (pow_nonneg hlam0.le _)
      _ = _ := by field_simp [hlam0.ne']
  exact (hbound μ hμ (L₀ X) hL (H X) hHone).2.trans
    ((mul_le_mul_of_nonneg_left (add_le_add hratio le_rfl) hC.le).trans htotal)

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), the same absolute
unweighted two-sided tail vanishes for the actual active prime-window mean,
uniformly for every original real inner source scale. -/
theorem activeOriginalPoissonGapTailUniform {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (sqrt X) X,
      (∑' b : ℤ, if H X < b.natAbs then
        ‖poissonDifferenceMean (activeTwoMean P₀ X u)
          (fun J => kernel (L₀ X) ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ≤ ε := by
  filter_upwards [rationalPoissonGapTailUniform hr ht ε hε,
    active_two_mean_uniform_le_two_lambda] with X htail hμ
  intro P₀ u hu
  exact htail _ (active_two_mean_nonneg P₀ X u) (hμ P₀ u hu)

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), absolute summability
and the exact printed quantitative bound for the actual active prime-window
mean, simultaneously at every admissible real inner source scale. -/
theorem activeOriginalPoissonGapTailBounds {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (sqrt X) X,
      Summable (fun b : ℤ => if H X < b.natAbs then
        ‖poissonDifferenceMean (activeTwoMean P₀ X u)
          (fun J => kernel (L₀ X) ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ∧
      (∑' b : ℤ, if H X < b.natAbs then
        ‖poissonDifferenceMean (activeTwoMean P₀ X u)
          (fun J => kernel (L₀ X) ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ≤
        C * (activeTwoMean P₀ X u / (H X : ℝ)^2 + L₀ X / H X) := by
  obtain ⟨C, hC, hbound⟩ := rationalPoissonGapTailBound hr ht
  refine ⟨C, hC, ?_⟩
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    L₀_tendsto.eventually_ge_atTop 1] with X hlam hL
  intro P₀ u _hu
  have hHlow : lambda X ^ (2 : ℕ) ≤ (H X : ℝ) := Nat.le_ceil _
  have hHone : 1 ≤ H X := by
    exact_mod_cast ((one_le_pow₀ hlam : (1 : ℝ) ≤ lambda X ^ (2 : ℕ)).trans hHlow)
  exact hbound _ (active_two_mean_nonneg P₀ X u) (L₀ X) hL (H X) hHone

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.rationalPoissonGapTailUniform
#print axioms LambertDigits.Foundations.Analytic.activeOriginalPoissonGapTailUniform

#print axioms LambertDigits.Foundations.Analytic.activeOriginalPoissonGapTailBounds
