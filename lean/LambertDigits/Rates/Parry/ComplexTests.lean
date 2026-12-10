import LambertDigits.Rates.Parry.VariationProjection
import LambertDigits.Poisson.Hits.PositionsComplex

/-! Finite complex tests of probability laws and the true dyadic positions. -/
noncomputable section
open Finset Real LambertDigits.Probability LambertDigits.Averages
open scoped Classical
namespace LambertDigits.Rates.Parry

/-- Total variation controls every bounded complex test, with no alphabet factor. -/
theorem finiteTV_complex_test {α : Type*} [Fintype α] (p q : α→ℝ) (F : α→ℂ)
    (hF : ∀ a,‖F a‖≤1) :
    ‖(∑ a,(p a:ℂ)*F a)-(∑ a,(q a:ℂ)*F a)‖≤2*finiteTV p q := by
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ a,‖(p a:ℂ)*F a-(q a:ℂ)*F a‖ := norm_sum_le _ _
    _ ≤ ∑ a,|p a-q a| := by
      apply sum_le_sum
      intro a _
      rw [←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hF a) (abs_nonneg _)).trans_eq (mul_one _)
    _ = _ := by unfold finiteTV finiteL1; ring

/-- The probability sample is the literal average on `(Y,2Y]`. -/
theorem dyadic_complexMean_eq {Y : ℝ} (hY : 1≤Y) (F : ℕ→ℂ) :
    (dyadicSample Y hY).complexMean F=(∑ n∈dyadicSet Y,F n)/((dyadicSet Y).card:ℂ) := by
  simp only [Sample.complexMean,dyadicSample,Sample.ofWeights,sum_const,nsmul_eq_mul,mul_one,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,one_div,mul_comm]
  rw [←sum_mul]
  simp [div_eq_mul_inv]

/-- Shifting a genuine dyadic complex test costs at most the two endpoint strips. -/
theorem dyadic_complexMean_shift {Y : ℝ} (hY : 2≤Y) (F : ℕ→ℂ)
    (hF : ∀ n,‖F n‖≤1) (k : ℕ) :
    ‖(dyadicSample Y (by linarith)).complexMean (fun n=>F (n+k))-
      (dyadicSample Y (by linarith)).complexMean F‖≤4*(k:ℝ)/Y := by
  have hY0 : 0<Y:=by linarith
  have hc:=dyadicSet_card_ge (show 1≤Y by linarith)
  have hc2 : Y/2≤((dyadicSet Y).card:ℝ):=by linarith
  have hc0 : 0<((dyadicSet Y).card:ℝ):=(half_pos hY0).trans_le hc2
  rw [dyadic_complexMean_eq,dyadic_complexMean_eq,←sub_div,norm_div,Complex.norm_natCast]
  have hh:=LambertDigits.Poisson.Hits.norm_sum_Ioc_shift_sub_le F hF ⌊Y⌋₊ ⌊2*Y⌋₊ k
    (Nat.floor_mono (by linarith))
  calc
    _ ≤ (2*(k:ℝ))/((dyadicSet Y).card:ℝ) :=
      div_le_div_of_nonneg_right hh hc0.le
    _ ≤ (2*(k:ℝ))/(Y/2) := div_le_div_of_nonneg_left (by positivity) (half_pos hY0) hc2
    _ = _ := by ring

#print axioms dyadic_complexMean_shift
end LambertDigits.Rates.Parry
