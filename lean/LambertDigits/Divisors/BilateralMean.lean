import LambertDigits.Divisors.FractionalBilateral

/-! # Finite mean bounds for the complete bilateral convolution -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-residue-moment`: constants factor out of the
literal finite mean, including the empty finite set.
-/
theorem finiteMean_const_mul {A : Type*} (s : Finset A) (C : ℝ) (F : A → ℝ) :
    LambertDigits.Thin.finiteMean s (fun z => C * F z) = C * LambertDigits.Thin.finiteMean s F := by
  simp only [LambertDigits.Thin.finiteMean, ← mul_sum, mul_div_assoc]

/-- `eq:pisot-trace-filter`: summable fractional domination
justifies passing a finite conditional mean through the bilateral sum,
and retains the original vanishing tail control.
-/
theorem finiteMean_bilateral_moment_le {A : Type*}
    (s : Finset A) (F : ℤ → A → ℝ) {α t : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (ht : 0 ≤ t)
    (B W : ℤ → ℝ) (hB : Summable B) (hW : Summable W)
    (hbound : ∀ z ∈ s, ∀ i, |F i z| ^ α ≤ B i)
    (hmean : ∀ i, LambertDigits.Thin.finiteMean s (fun z => |F i z| ^ α) ≤ W i * t) :
    LambertDigits.Thin.finiteMean s (fun z => |∑' i, F i z| ^ α) ≤
      (∑' i, W i) * t := by
  have hs (z : A) (hz : z ∈ s) : Summable (fun i => |F i z| ^ α) :=
    hB.of_nonneg_of_le (fun i => Real.rpow_nonneg (abs_nonneg _) α) (hbound z hz)
  have hnonneg (i : ℤ) : 0 ≤ LambertDigits.Thin.finiteMean s (fun z => |F i z| ^ α) :=
    LambertDigits.Thin.finiteMean_nonneg s (fun z hz => Real.rpow_nonneg (abs_nonneg _) α)
  have hsm := (hW.mul_right t).of_nonneg_of_le hnonneg hmean
  calc
    _ ≤ ∑' i, LambertDigits.Thin.finiteMean s (fun z => |F i z| ^ α) :=
      finiteMean_abs_tsum_rpow_le s F hα hα1 hs
    _ ≤ ∑' i, W i * t := hsm.tsum_le_tsum hmean (hW.mul_right t)
    _ = _ := tsum_mul_right

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.finiteMean_const_mul
#print axioms LambertDigits.Divisors.finiteMean_bilateral_moment_le
