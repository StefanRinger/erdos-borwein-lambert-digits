import LambertDigits.Additive.NonlinearInnerVoid

/-! # Literal outside-source recovery of nonlinear inner voids -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
inner void on the unchanged target cells is controlled by the original
nonvalue test and the genuine full-word outside-source test. -/
theorem nonlinearInnerVoidMeanLeOutputExterior (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L n : ℕ) :
    nonlinearInnerVoidMean w ds x₀ ell L n ≤
      (∑d∈ds,intervalWordTest (TameModel.emptyIndicator w) x₀ ell (coverIndex d n))/
        (ds.card : ℝ)+
      (∑d∈ds,TameModel.outsideCellTest w (coverIndex d n) L x₀ ell)/(ds.card : ℝ) := by
  have h := div_le_div_of_nonneg_right
    (sum_le_sum (s := cells ds x₀ ell) (fun dx _ =>
      nonlinearInnerVoidIndicatorLe w (coverIndex dx.1 n) L dx.2))
    (Nat.cast_nonneg (ds.card*(ell-x₀)) (α := ℝ))
  rw [sum_add_distrib,add_div] at h
  apply h.trans_eq
  simp only [cells,sum_product,intervalWordTest,TameModel.outsideCellTest,
    ←sum_div,div_div,Nat.cast_mul,mul_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
AP source mean commutes with every finite original word average. -/
theorem nonlinearSampleWordAverage (ds : Finset ℕ) (N : ℝ) {Q : ℕ} (hQ : 0 < Q)
    (f : ℕ → ℕ → ℝ) :
    samplesMean N Q (fun n => (∑d∈ds,f d n)/(ds.card : ℝ))=
      (∑d∈ds,samplesMean N Q (f d))/(ds.card : ℝ) := by
  simp_rw [←sum_point_mass_mul hQ]
  simp_rw [←mul_div_assoc,mul_sum,←sum_div]
  rw [sum_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
original AP average of inner voids is bounded by the original output-word
mean and the genuine exterior-cell mean, with no length loss. -/
theorem nonlinearInnerVoidSampleLeOutputExterior (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L : ℕ) (N : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    samplesMean N Q (fun n => nonlinearInnerVoidMean w ds x₀ ell L n) ≤
      (∑d∈ds,samplesMean N Q (fun n =>
        intervalWordTest (TameModel.emptyIndicator w) x₀ ell (coverIndex d n)))/(ds.card : ℝ)+
      (∑d∈ds,samplesMean N Q (fun n =>
        TameModel.outsideCellTest w (coverIndex d n) L x₀ ell))/(ds.card : ℝ) := by
  rw [←nonlinearSampleWordAverage ds N hQ,←nonlinearSampleWordAverage ds N hQ]
  simp_rw [←sum_point_mass_mul hQ]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have h := mul_le_mul_of_nonneg_left
    (nonlinearInnerVoidMeanLeOutputExterior w ds x₀ ell L n) (point_mass_nonneg N Q n)
  simpa only [mul_add] using h

end LambertDigits.Additive
