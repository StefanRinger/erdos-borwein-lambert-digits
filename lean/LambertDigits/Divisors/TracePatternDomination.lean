import LambertDigits.Divisors.TraceDecay

/-! # Polynomial divisor bounds against every shifted trace kernel -/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: shifting an integer argument
costs at most a fixed multiplicative factor in every polynomial weight.
-/
theorem natAbs_weight_shift_le (h j : ℤ) :
    1 + (h.natAbs : ℝ) ≤
      (1 + (j.natAbs : ℝ)) * (1 + ((h+j).natAbs : ℝ)) := by
  have hh : h.natAbs ≤ (h+j).natAbs + j.natAbs := by
    simpa only [add_sub_cancel_right] using Int.natAbs_sub_le (h+j) j
  have hhR : (h.natAbs : ℝ) ≤ ((h+j).natAbs : ℝ) + (j.natAbs : ℝ) := by
    exact_mod_cast hh
  nlinarith [Nat.cast_nonneg (α := ℝ) j.natAbs,
    Nat.cast_nonneg (α := ℝ) (h+j).natAbs,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) j.natAbs)
      (Nat.cast_nonneg (α := ℝ) (h+j).natAbs)]

/-- `eq:pisot-trace-filter`: every polynomially bounded
positive divisor majorant is summable against every shifted fractional
trace kernel. The shift is arbitrary and fixed.
-/
theorem traceKernel_pattern_weight_summable {β α : ℝ}
    (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hα : 0 < α)
    (D : ℤ → ℕ) {A : ℝ} (hA : 0 ≤ A) (e : ℕ)
    (hD : ∀ h : ℤ, (D h : ℝ) ≤ A * (1 + (h.natAbs : ℝ)) ^ e)
    (j : ℤ) :
    Summable (fun h : ℤ => |traceKernel hβ (h+j)| ^ α * (D h : ℝ)) := by
  let w : ℤ → ℝ := fun h => (1 + (h.natAbs : ℝ)) ^ e * |traceKernel hβ h| ^ α
  have hw : Summable w := traceKernel_polynomial_summable hβ hα e
  have hs : Summable (fun h : ℤ =>
      (A * (1 + (j.natAbs : ℝ)) ^ e) * w (h+j)) :=
    (hw.comp_injective (add_left_injective j)).mul_left _
  apply hs.of_nonneg_of_le (fun h => by positivity)
  intro h
  have hp : (D h : ℝ) ≤
      (A * (1 + (j.natAbs : ℝ)) ^ e) * (1 + ((h+j).natAbs : ℝ)) ^ e := by
    calc
      _ ≤ A * (1 + (h.natAbs : ℝ)) ^ e := hD h
      _ ≤ A * ((1 + (j.natAbs : ℝ)) * (1 + ((h+j).natAbs : ℝ))) ^ e :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (natAbs_weight_shift_le h j) e) hA
      _ = _ := by rw [mul_pow]; ring
  exact (mul_le_mul_of_nonneg_left hp
    (Real.rpow_nonneg (abs_nonneg _) α)).trans_eq (by dsimp [w]; ring)

/-- `eq:pisot-trace-filter`: the same positive divisor
majorant also controls the kernel without its polynomial weight.
-/
theorem summable_kernel_of_summable_positive_weight
    (K : ℤ → ℝ) (D : ℤ → ℕ) (hD : ∀ h, 0 < D h) (α : ℝ)
    (hs : Summable (fun h => |K h| ^ α * (D h : ℝ))) :
    Summable (fun h => |K h| ^ α) := by
  apply hs.of_nonneg_of_le (fun h => Real.rpow_nonneg (abs_nonneg _) α)
  intro h
  exact le_mul_of_one_le_right (Real.rpow_nonneg (abs_nonneg _) α)
    (by exact_mod_cast hD h)

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.natAbs_weight_shift_le
#print axioms LambertDigits.Divisors.traceKernel_pattern_weight_summable
#print axioms LambertDigits.Divisors.summable_kernel_of_summable_positive_weight
