import LambertDigits.Divisors.LogarithmicWindow
import LambertDigits.Thin.SparseAsymptotics

/-! # The logarithmic observation shift in the second comparison

A polynomially bounded amplitude contributes only a logarithmic shift.
Consequently the uniform square-root tail still vanishes at the actual
residual support minimum.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: enlarging a nonnegative
amplitude to at least one never decreases its selected shift.
-/
theorem geometricShift_le_max_one {β A : ℝ} (hβ : 1 < β) (hA : 0 ≤ A) :
    geometricShift β A ≤ geometricShift β (max 1 A) := by
  rcases eq_or_lt_of_le hA with hzero | hpos
  · rw [← hzero]
    simp only [geometricShift, mul_zero, Real.logb_zero, Nat.ceil_zero]
    exact Nat.zero_le _
  · exact Nat.ceil_mono (Real.logb_le_logb_of_le hβ
      (mul_pos (by norm_num : (0 : ℝ) < 4) hpos)
      (mul_le_mul_of_nonneg_left (le_max_right 1 A) (by norm_num)))

/-- `thm:pisot-large-divisors`: the square-root tail absorbs
the actual geometric shift of every nonnegative polynomial amplitude.
-/
theorem geometricShift_polynomial_decay {β B : ℝ} (hβ : 1 < β)
    (_hB : 0 < B) (e : ℕ) (A : ℕ → ℝ)
    (hA : ∀ n, 0 ≤ A n)
    (hbound : ∀ n : ℕ, 0 < n → A n ≤ B * ((n : ℝ) + 2) ^ e) :
    Tendsto (fun n : ℕ => ((n-1 : ℕ) : ℝ) ^ (-(1 : ℝ)/2) *
      (1 + (geometricShift β (A n) : ℝ))) atTop (𝓝 0) := by
  obtain ⟨L, hL, hshift⟩ :=
    geometricShift_logarithmic_bound hβ
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 B)) e
  have hlogshift (n : ℕ) (hn : 0 < n) :
      (geometricShift β (A n) : ℝ) ≤ L * Real.log (2 * (n : ℝ)) := by
    have hpow : 1 ≤ ((n : ℝ) + 2) ^ e :=
      one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have hmax : max 1 (A n) ≤ max 1 B * ((n : ℝ) + 2) ^ e := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left 1 B) hpow
      · exact (hbound n hn).trans (mul_le_mul_of_nonneg_right
          (le_max_right 1 B) (by positivity))
    exact (Nat.cast_le.mpr (geometricShift_le_max_one hβ (hA n))).trans
      (hshift n hn (max 1 (A n)) (le_max_left _ _) hmax)
  have hx : Tendsto (fun n : ℕ => ((n-1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
  have hpow : Tendsto (fun n : ℕ => ((n-1 : ℕ) : ℝ) ^ (-(1 : ℝ)/2))
      atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hx
  have hlog : Tendsto (fun n : ℕ => ((n-1 : ℕ) : ℝ) ^ (-(1 : ℝ)/2) *
      Real.log ((n-1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, pow_one, Function.comp_def] using
      (LambertDigits.Thin.polylog_decay_tendsto_zero (by norm_num : (0 : ℝ) < 1/2) 1).comp hx
  have hmajor := (hpow.const_mul (1 + L * Real.log 4)).add (hlog.const_mul L)
  simp only [mul_zero, add_zero] at hmajor
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hmajor
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn0 : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hminus : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hbase : 2 * (n : ℝ) ≤ 4 * ((n-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  have hlogn := Real.log_le_log (show 0 < 2 * (n : ℝ) by positivity) hbase
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hminus.ne'] at hlogn
  calc
    _ ≤ ((n-1 : ℕ) : ℝ) ^ (-(1 : ℝ)/2) *
        (1 + L * Real.log (2 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (hlogshift n hn0)) (by positivity)
    _ ≤ ((n-1 : ℕ) : ℝ) ^ (-(1 : ℝ)/2) *
        (1 + L * (Real.log 4 + Real.log ((n-1 : ℕ) : ℝ))) := by
      gcongr
    _ = _ := by ring

/-- `thm:pisot-large-divisors`: the genuine residual minimum
makes the complete shifted square-root error tend to zero. The positive
normalizing constants and the coefficient bound are arbitrary and fixed.
-/
theorem residual_geometricShift_decay {β q J C : ℝ} (hβ : 1 < β)
    (hq : 0 < q) (hJ : 0 < J) (hC : 0 < C) (e : ℕ)
    {c : ℕ → ℤ}
    (hbound : ∀ n : ℕ, 0 < n → |(c n : ℝ)| ≤ C * (n : ℝ) ^ e)
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) :
    Tendsto (fun H : ℕ => ((LambertDigits.Thin.residualMinimum c H-1 : ℕ) : ℝ) ^ (-(1 : ℝ)/2) *
      (1 + (geometricShift β (q * J * |(c (LambertDigits.Thin.residualMinimum c H) : ℝ)|) : ℝ)))
      atTop (𝓝 0) := by
  have hpoly (n : ℕ) (hn : 0 < n) :
      q * J * |(c n : ℝ)| ≤ (q*J*C) * ((n : ℝ)+2) ^ e := by
    calc
      _ ≤ q * J * (C * (n : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left (hbound n hn) (mul_pos hq hJ).le
      _ ≤ q * J * (C * ((n : ℝ)+2) ^ e) := by gcongr; linarith
      _ = _ := by ring
  exact (geometricShift_polynomial_decay hβ (mul_pos (mul_pos hq hJ) hC) e
    (fun n => q * J * |(c n : ℝ)|) (fun n => by positivity) hpoly).comp
      (LambertDigits.Thin.residualMinimum_tendsto hinf)

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.geometricShift_le_max_one
#print axioms LambertDigits.Divisors.geometricShift_polynomial_decay
#print axioms LambertDigits.Divisors.residual_geometricShift_decay
