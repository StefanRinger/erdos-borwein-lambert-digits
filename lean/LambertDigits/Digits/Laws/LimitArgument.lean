import LambertDigits.Digits.Laws.SeriesApproximation

/-!
# The two stage limiting argument

For fixed R, the logarithmic average of the finite test converges.
A uniform positive bound for its limit, followed only afterwards by
a vanishing truncation error, excludes convergence of the original
sequence to zero. A limit of the original sequence is not assumed.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

theorem tendsto_tail_factor (R : ℕ) :
    Tendsto (fun N : ℕ => (LambertDigits.Averages.harm N + R + 2) / Real.log N)
      atTop (𝓝 1) := by
  have hc := LambertDigits.Averages.tendsto_log_natCast_atTop.inv_tendsto_atTop.const_mul ((R : ℝ) + 2)
  have hh := LambertDigits.Averages.tendsto_harm_div_log.add hc
  simpa only [mul_zero, add_zero] using hh.congr (fun N => by simp only [Pi.inv_apply]; ring)

theorem tendsto_binary_decay (C : ℝ) :
    Tendsto (fun R : ℕ => C / (2 : ℝ) ^ R) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  simpa only [mul_zero, div_eq_mul_inv, one_mul, inv_pow] using h

/-- A nonzero finite-product limit survives a uniform averaged cutoff error. -/
theorem logMean_not_tendsto_zero_of_finite_tests
    (a : ℕ → ℂ) (f : ℕ → ℕ → ℂ) (P : ℕ → ℂ) {C δ : ℝ}
    (hδ : 0 < δ)
    (hP : ∀ R : ℕ, 1 ≤ R → δ ≤ ‖P R‖)
    (hf : ∀ R : ℕ, 1 ≤ R → Tendsto (logMean (f R)) atTop (𝓝 (P R)))
    (herr : ∀ R N : ℕ, 1 ≤ R → 2 ≤ N →
      ‖logMean a N - logMean (f R) N‖ ≤
        (C / (2 : ℝ) ^ R) *
          (LambertDigits.Averages.harm N + R + 2) / Real.log N) :
    ¬ Tendsto (logMean a) atTop (𝓝 0) := by
  intro ha
  have hlimbound (R : ℕ) (hR : 1 ≤ R) : ‖P R‖ ≤ C / (2 : ℝ) ^ R := by
    have hl : Tendsto (fun N : ℕ => ‖logMean a N - logMean (f R) N‖)
        atTop (𝓝 ‖P R‖) := by
      simpa using (ha.sub (hf R hR)).norm
    have hu : Tendsto (fun N : ℕ =>
        (C / (2 : ℝ) ^ R) * (LambertDigits.Averages.harm N + R + 2) / Real.log N)
        atTop (𝓝 (C / (2 : ℝ) ^ R)) := by
      simpa only [mul_one, mul_div_assoc] using
        (tendsto_tail_factor R).const_mul (C / (2 : ℝ) ^ R)
    exact le_of_tendsto_of_tendsto hl hu
      ((eventually_ge_atTop 2).mono (fun N hN => herr R N hR hN))
  have hsmall := (tendsto_binary_decay C).eventually_lt_const hδ
  obtain ⟨R, hR, hsmallR⟩ := ((eventually_ge_atTop 1).and hsmall).exists
  exact (not_lt_of_ge ((hP R hR).trans (hlimbound R hR))) hsmallR

end LambertDigits.Digits.Laws
