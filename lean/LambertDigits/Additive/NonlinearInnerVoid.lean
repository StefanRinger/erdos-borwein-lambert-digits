import LambertDigits.Additive.NonlinearSourceCounts
import LambertDigits.Additive.PhaseVoidExterior

/-! # Literal inner voids of the original nonlinear source words -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
inner-source void test on every original unphased target cell. -/
def nonlinearInnerVoidMean (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L n : ℕ) : ℝ :=
  (∑dx∈cells ds x₀ ell,
    if arithmeticInnerCount w (coverIndex dx.1 n) L dx.2=0 then (1 : ℝ) else 0)/
      (ds.card*(ell-x₀) : ℕ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
inner-source void proportion is nonnegative, including empty cell sets. -/
theorem nonlinearInnerVoidMeanNonneg (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L n : ℕ) : 0≤nonlinearInnerVoidMean w ds x₀ ell L n := by
  unfold nonlinearInnerVoidMean
  exact div_nonneg (sum_nonneg (fun dx _ => by split_ifs <;> norm_num)) (Nat.cast_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
inner-source void proportion keeps its original unit bound. -/
theorem nonlinearInnerVoidMeanLeOne (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L n : ℕ) : nonlinearInnerVoidMean w ds x₀ ell L n≤1 := by
  have h : (∑dx∈cells ds x₀ ell,
      if arithmeticInnerCount w (coverIndex dx.1 n) L dx.2=0 then (1 : ℝ) else 0)≤
      (ds.card*(ell-x₀) : ℕ) := by
    calc
      _ ≤ ∑_dx∈cells ds x₀ ell,(1 : ℝ) :=
        sum_le_sum (fun dx _ => by split_ifs <;> norm_num)
      _ = _ := by simp only [sum_const,nsmul_eq_mul,mul_one,card_cells]
  exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans (div_self_le_one _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), complete
source-list voids equal the literal original inner-source cell average. -/
theorem nonlinearFullSourceVoidMean (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a n : ℕ) (hpos : ∀d∈ds,0<d)
    (hcover : ∀d∈ds,∀j∈Icc 1 L,sourceShift d a j∈T) :
    emptyProportion (nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True))=
      nonlinearInnerVoidMean w ds x₀ ell L n := by
  rw [empty_proportion_eq_sum]
  unfold nonlinearInnerVoidMean
  congr 1
  simp_rw [nonlinearFullSourceHitsEqInner w ds T x₀ ell L a n hpos hcover]
  exact sum_cells_encoding ds x₀ ell
    (fun dx => if arithmeticInnerCount w (coverIndex dx.1 n) L dx.2=0 then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), an actual
empty inner fiber is a genuine nonvalue or is hit by a genuine outside source. -/
theorem nonlinearInnerVoidIndicatorLe (w : ℕ → ℕ) (m L x : ℕ) :
    (if arithmeticInnerCount w m L x=0 then (1 : ℝ) else 0)≤
      TameModel.emptyIndicator w (m+x)+
        if TameModel.outsideHits w m L x then 1 else 0 := by
  by_cases hout : TameModel.outsideHits w m L x
  · rw [if_pos hout]
    have h := TameModel.empty_indicator_nonneg w (m+x)
    split_ifs <;> linarith
  · rw [if_neg hout,add_zero,arithmeticInnerCountEqH w m L x hout]
    exact le_rfl

end LambertDigits.Additive
