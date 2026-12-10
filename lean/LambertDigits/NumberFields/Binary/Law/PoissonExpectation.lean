import LambertDigits.NumberFields.Binary.Law.PoissonDifference

/-! # Symmetry and exact expectation rules for all weighted prime classes -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law.WeightedPoisson
variable {ι : Type} [Fintype ι]

/-- Exchange the two independent full class vectors. -/
def flip : Source ι ≃ Source ι where
  toFun x bi := x (!bi.1, bi.2)
  invFun x bi := x (!bi.1, bi.2)
  left_inv := by intro x; funext bi; rcases bi with ⟨b, i⟩; cases b <;> rfl
  right_inv := by intro x; funext bi; rcases bi with ⟨b, i⟩; cases b <;> rfl

theorem sourceLaw_flip (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (x : Source ι) :
    (sourceLaw μ hμ).mass (flip x) = (sourceLaw μ hμ).mass x := by
  simp only [sourceLaw, poissonProductWeight, finiteProductWeight,
    Fintype.prod_prod_type, Fintype.prod_bool, flip, Equiv.coe_fn_mk,
    Bool.not_true, Bool.not_false]
  ring

theorem difference_flip (w : ι → ℕ) (x : Source ι) :
    difference w (flip x) = -difference w x := by
  simp only [difference, flip, Equiv.coe_fn_mk, Bool.not_true, Bool.not_false]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- The actual weighted difference law is symmetric without any approximation. -/
theorem mean_reflection (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (F : ℤ → ℂ) :
    mean w μ hμ (fun J => F (-J)) = mean w μ hμ F := by
  unfold mean complexMean
  simpa only [sourceLaw_flip, difference_flip] using
    (flip (ι := ι)).tsum_eq (fun x : Source ι =>
      ((sourceLaw μ hμ).mass x : ℂ) * F (difference w x))

theorem mean_sub (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (F G : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) (hG : ∀ j, ‖G j‖ ≤ M) :
    mean w μ hμ F - mean w μ hμ G = mean w μ hμ (fun j => F j - G j) :=
  complex_mean_sub (sourceLaw μ hμ) _ _ (fun x => hF _) (fun x => hG _)

theorem mean_add (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (F G : ℤ → ℂ) {MF MG : ℝ} (hF : ∀ j, ‖F j‖ ≤ MF) (hG : ∀ j, ‖G j‖ ≤ MG) :
    mean w μ hμ (fun j => F j + G j) = mean w μ hμ F + mean w μ hμ G := by
  unfold mean complexMean
  simp_rw [mul_add]
  exact (mean_summable w μ hμ F hF).tsum_add (mean_summable w μ hμ G hG)

theorem mean_const_mul (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (z : ℂ) (F : ℤ → ℂ) : mean w μ hμ (fun j => z * F j) = z * mean w μ hμ F := by
  unfold mean complexMean
  simp_rw [mul_left_comm _ z]
  exact tsum_mul_left

theorem mean_finset_sum (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {I : Type} (S : Finset I) (F : I → ℤ → ℂ) (M : I → ℝ)
    (hF : ∀ i ∈ S, ∀ j, ‖F i j‖ ≤ M i) :
    mean w μ hμ (fun j => ∑ i ∈ S, F i j) = ∑ i ∈ S, mean w μ hμ (F i) := by
  unfold mean complexMean
  simp_rw [mul_sum]
  exact Summable.tsum_finsetSum (fun i hi => mean_summable w μ hμ (F i) (hF i hi))

/-- The actual tail controls every bounded test with a sharper central bound. -/
theorem mean_two_bounds (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {R a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (F : ℤ → ℂ)
    (hglobal : ∀ J, ‖F J‖ ≤ B)
    (hcentral : ∀ J : ℤ, |(J : ℝ)| ≤ R → ‖F J‖ ≤ a) :
    ‖mean w μ hμ F‖ ≤ a + B * tail w μ hμ R := by
  let d := sourceLaw μ hμ
  have hsum : HasSum (fun x => d.mass x * a +
      B * (if R < |(difference w x : ℝ)| then d.mass x else 0))
      (a + B * tail w μ hμ R) := by
    simpa only [one_mul, tail, d, DiscreteDistribution.eventMass] using
      (d.sum.mul_right a).add ((d.event_summable (fun x => R < |(difference w x : ℝ)|)).hasSum.mul_left B)
  change ‖∑' x : Source ι, (d.mass x : ℂ) * F (difference w x)‖ ≤ _
  apply tsum_of_norm_bounded hsum
  intro x
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (d.nonneg x)]
  by_cases hx : R < |(difference w x : ℝ)|
  · rw [if_pos hx]
    have hh := mul_le_mul_of_nonneg_left (hglobal (difference w x)) (d.nonneg x)
    nlinarith [mul_nonneg (d.nonneg x) ha]
  · rw [if_neg hx, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (hcentral _ (not_lt.mp hx)) (d.nonneg x)

#print axioms mean_reflection
#print axioms mean_two_bounds
end LambertDigits.NumberFields.Binary.Law.WeightedPoisson
