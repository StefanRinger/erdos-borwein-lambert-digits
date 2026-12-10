import LambertDigits.Divisors.KernelExponential

/-! # A quantitative bilateral window-tail estimate

The whole coefficient difference vanishes in a centered window. Its
remaining polynomial growth is absorbed by the exponential trace kernel,
as used in  `thm:pisot-large-divisors`.
-/

noncomputable section
open scoped BigOperators

namespace LambertDigits.Divisors

/-- Shifting an exponentially decaying kernel costs one explicit exponential factor. -/
theorem exponential_kernel_shift_bound
    (K : ℤ → ℝ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hK : ∀ i : ℤ, |K i| ≤ C * Real.exp (-c * (i.natAbs : ℝ)))
    (h : ℤ) (j : ℕ) :
    |K (h + (j : ℤ))| ≤ C * Real.exp (c * j - c * (h.natAbs : ℝ)) := by
  have htri : h.natAbs ≤ (h + (j : ℤ)).natAbs + j := by
    simpa only [add_sub_cancel_right, Int.natAbs_natCast] using
      Int.natAbs_sub_le (h + (j : ℤ)) (j : ℤ)
  have htriR : (h.natAbs : ℝ) ≤ ((h + (j : ℤ)).natAbs : ℝ) + j := by
    exact_mod_cast htri
  apply (hK _).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  nlinarith only [mul_nonneg hc (sub_nonneg.mpr htriR)]

/-- The pointwise estimate separates the window size from a summable
polynomially weighted exponential, with no termwise divisor approximation. -/
theorem polynomial_window_tail_pointwise
    (K f : ℤ → ℝ) {C A c W : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hc : 0 < c)
    (hK : ∀ i : ℤ, |K i| ≤ C * Real.exp (-c * (i.natAbs : ℝ)))
    (e : ℕ) (hf : ∀ h : ℤ, |f h| ≤ A * (1 + (h.natAbs : ℝ)) ^ e)
    (hwindow : ∀ h : ℤ, (h.natAbs : ℝ) < W → f h = 0)
    (j : ℕ) (h : ℤ) :
    |K (h + (j : ℤ)) * f h| ≤
      (C * A * Real.exp (c * j - c * W / 2)) *
        ((1 + (h.natAbs : ℝ)) ^ e * Real.exp (-(c / 2) * (h.natAbs : ℝ))) := by
  by_cases hh : (h.natAbs : ℝ) < W
  · rw [hwindow h hh, mul_zero, abs_zero]
    positivity
  · have hW : W ≤ (h.natAbs : ℝ) := le_of_not_gt hh
    have hexp : Real.exp (c * j - c * (h.natAbs : ℝ)) ≤
        Real.exp (c * j - c * W / 2) * Real.exp (-(c / 2) * (h.natAbs : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hW)]
    rw [abs_mul]
    calc
      _ ≤ (C * Real.exp (c * j - c * (h.natAbs : ℝ))) *
          (A * (1 + (h.natAbs : ℝ)) ^ e) :=
        mul_le_mul (exponential_kernel_shift_bound K hC hc.le hK h j) (hf h)
          (abs_nonneg _) (by positivity)
      _ ≤ (C * (Real.exp (c * j - c * W / 2) *
          Real.exp (-(c / 2) * (h.natAbs : ℝ)))) *
          (A * (1 + (h.natAbs : ℝ)) ^ e) := by gcongr
      _ = _ := by ring

/-- A finite centered agreement window gives a quantitative bound for the
entire bilateral remainder, including both expanding and contracting indices. -/
theorem polynomial_window_tail_bound
    (K f : ℤ → ℝ) {C A c W : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hc : 0 < c)
    (hK : ∀ i : ℤ, |K i| ≤ C * Real.exp (-c * (i.natAbs : ℝ)))
    (e : ℕ) (hf : ∀ h : ℤ, |f h| ≤ A * (1 + (h.natAbs : ℝ)) ^ e)
    (hwindow : ∀ h : ℤ, (h.natAbs : ℝ) < W → f h = 0)
    (j : ℕ) :
    Summable (fun h : ℤ => K (h + (j : ℤ)) * f h) ∧
      |∑' h : ℤ, K (h + (j : ℤ)) * f h| ≤
        (C * A * Real.exp (c * j - c * W / 2)) *
          ∑' h : ℤ, (1 + (h.natAbs : ℝ)) ^ e *
            Real.exp (-(c / 2) * (h.natAbs : ℝ)) := by
  have hs := (summable_int_polynomial_exp (half_pos hc) e).mul_left
    (C * A * Real.exp (c * j - c * W / 2))
  have hb (h : ℤ) := polynomial_window_tail_pointwise K f hC hA hc hK e hf hwindow j h
  refine ⟨hs.of_norm_bounded (fun h => by simpa only [Real.norm_eq_abs] using hb h), ?_⟩
  have ht := tsum_of_norm_bounded (f := fun h : ℤ => K (h + (j : ℤ)) * f h) hs.hasSum
    (fun h => by simpa only [Real.norm_eq_abs] using hb h)
  simpa only [Real.norm_eq_abs, tsum_mul_left] using ht

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.exponential_kernel_shift_bound
#print axioms LambertDigits.Divisors.polynomial_window_tail_pointwise
#print axioms LambertDigits.Divisors.polynomial_window_tail_bound
