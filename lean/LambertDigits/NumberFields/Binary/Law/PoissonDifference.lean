import LambertDigits.MultiValue.Model.Exponential.PoissonLinearMoments
import LambertDigits.Collision.PoissonExpectation

/-! # The genuine weighted Poisson difference

all exponent classes remain in the independent
source. The difference is symmetric, has mean zero and variance
twice the sum of squared prime weights times their actual means.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.MultiValue.Model.Exponential
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law.WeightedPoisson
variable {ι : Type} [Fintype ι]

abbrev Source (ι : Type) := Bool × ι → ℕ

/-- The literal independent pair of complete class vectors. -/
def sourceLaw (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) : DiscreteDistribution (Source ι) where
  mass := poissonProductWeight (fun bi : Bool × ι => μ bi.2)
  nonneg := poissonProductWeight_nonneg (fun bi => hμ bi.2)
  sum := hasSum_poissonProductWeight (fun bi => hμ bi.2)

/-- The integer difference of the two actual weighted counts. -/
def difference (w : ι → ℕ) (x : Source ι) : ℤ :=
  ∑ i, (w i : ℤ) * ((x (true, i) : ℤ) - x (false, i))

/-- Its exact second moment. -/
def variance (w : ι → ℕ) (μ : ι → ℝ) : ℝ :=
  2 * ∑ i, (w i : ℝ)^2 * μ i

theorem difference_eq_centered (w : ι → ℕ) (μ : ι → ℝ) (x : Source ι) :
    (difference w x : ℝ) = centeredPoissonLinearForm
      (fun bi : Bool × ι => if bi.1 then (w bi.2 : ℝ) else -(w bi.2 : ℝ))
      (fun bi : Bool × ι => μ bi.2) x := by
  simp only [difference, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
    centeredPoissonLinearForm, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
    if_false, if_true]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem variance_eq (w : ι → ℕ) (μ : ι → ℝ) :
    (∑ bi : Bool × ι,
      (if bi.1 then (w bi.2 : ℝ) else -(w bi.2 : ℝ))^2 * μ bi.2) = variance w μ := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
    if_false, if_true, neg_sq, variance]
  ring

/-- The complete weighted difference has exactly zero first moment. -/
theorem firstMoment (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    HasSum (fun x => (sourceLaw μ hμ).mass x * (difference w x : ℝ)) 0 := by
  simpa only [sourceLaw, difference_eq_centered w μ] using
    hasSum_centeredPoissonLinearForm (fun bi : Bool × ι => hμ bi.2)
      (fun bi : Bool × ι => if bi.1 then (w bi.2 : ℝ) else -(w bi.2 : ℝ))

/-- The complete weighted difference has its true second moment. -/
theorem secondMoment (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    HasSum (fun x => (sourceLaw μ hμ).mass x * (difference w x : ℝ)^2) (variance w μ) := by
  simpa only [sourceLaw, difference_eq_centered w μ, variance_eq w μ] using
    hasSum_centeredPoissonLinearForm_sq (fun bi : Bool × ι => hμ bi.2)
      (fun bi : Bool × ι => if bi.1 then (w bi.2 : ℝ) else -(w bi.2 : ℝ))

/-- The literal tail of the weighted difference. -/
def tail (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (R : ℝ) : ℝ :=
  (sourceLaw μ hμ).eventMass (fun x => R < |(difference w x : ℝ)|)

/-- A closed Chebyshev bound with the actual weighted variance. -/
theorem tail_le (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {R : ℝ} (hR : 0 < R) : tail w μ hμ R ≤ variance w μ / R^2 := by
  have hh := centeredPoissonLinearForm_chebyshev
    (fun bi : Bool × ι => hμ bi.2)
    (fun bi : Bool × ι => if bi.1 then (w bi.2 : ℝ) else -(w bi.2 : ℝ)) hR
  rw [variance_eq w μ] at hh
  simpa only [tail, DiscreteDistribution.eventMass, sourceLaw, weightedEventMass,
    ← difference_eq_centered w μ, Set.indicator, Set.mem_setOf_eq] using hh

/-- Exact expectation under the full weighted difference distribution. -/
def mean (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (F : ℤ → ℂ) : ℂ :=
  complexMean (sourceLaw μ hμ) (fun x => F (difference w x))

theorem mean_summable (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) :
    Summable (fun x => ((sourceLaw μ hμ).mass x : ℂ) * F (difference w x)) :=
  complex_mean_summable (sourceLaw μ hμ) _ (fun x => hF _)

theorem norm_mean_le (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) : ‖mean w μ hμ F‖ ≤ M :=
  norm_complex_mean_le (sourceLaw μ hμ) _ (fun x => hF _)

theorem mean_const (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (z : ℂ) :
    mean w μ hμ (fun _ => z) = z := by
  unfold mean complexMean
  rw [tsum_mul_right, ← Complex.ofReal_tsum, (sourceLaw μ hμ).sum.tsum_eq]
  simp

#print axioms secondMoment
#print axioms tail_le
end LambertDigits.NumberFields.Binary.Law.WeightedPoisson
