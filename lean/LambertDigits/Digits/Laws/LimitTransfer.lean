import LambertDigits.Digits.Laws.LimitArgument

/-!
# The stronger truncation transfer with an existing limit

This theorem is needed for the optional extension to all Fourier
coefficients. The nonnormality endpoints continue to use the weaker
two stage limiting theorem and are independent of this extension.
-/

open Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

theorem logMean_tendsto_of_finite_tests
    (a : ℕ → ℂ) (f : ℕ → ℕ → ℂ) (P : ℕ → ℂ) {C : ℝ} {L : ℂ}
    (hC : 0 ≤ C)
    (hP : Tendsto P atTop (𝓝 L))
    (hf : ∀ R : ℕ, 1 ≤ R → Tendsto (logMean (f R)) atTop (𝓝 (P R)))
    (herr : ∀ R N : ℕ, 1 ≤ R → 2 ≤ N →
      ‖logMean a N - logMean (f R) N‖ ≤
        (C / (2 : ℝ) ^ R) *
          (LambertDigits.Averages.harm N + R + 2) / Real.log N) :
    Tendsto (logMean a) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hε6 : 0 < ε / 6 := by positivity
  have hpclose : ∀ᶠ R in atTop, ‖P R - L‖ < ε / 3 := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hP) (ε / 3) hε3
  have hdecay : ∀ᶠ R in atTop, C / (2 : ℝ) ^ R < ε / 6 :=
    (tendsto_binary_decay C).eventually_lt_const hε6
  obtain ⟨R, hR, hsmall, hclose⟩ :=
    ((eventually_ge_atTop 1).and (hdecay.and hpclose)).exists
  have hfactor : ∀ᶠ N : ℕ in atTop,
      (LambertDigits.Averages.harm N + R + 2) / Real.log N < 2 :=
    (tendsto_tail_factor R).eventually_lt_const (by norm_num)
  have htest : ∀ᶠ N : ℕ in atTop, ‖logMean (f R) N - P R‖ < ε / 3 := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (hf R hR)) (ε / 3) hε3
  filter_upwards [eventually_ge_atTop 2, hfactor, htest] with N hN hfac htestN
  have hc : 0 ≤ C / (2 : ℝ) ^ R := by positivity
  have herror : ‖logMean a N - logMean (f R) N‖ < ε / 3 := by
    have hbound := herr R N hR hN
    rw [mul_div_assoc] at hbound
    have hm := mul_le_mul_of_nonneg_left hfac.le hc
    have hstrict : C / (2 : ℝ) ^ R * 2 < ε / 3 := by linarith
    exact hbound.trans_lt (hm.trans_lt hstrict)
  rw [dist_eq_norm]
  have htri := norm_add_le (logMean a N - logMean (f R) N)
    (logMean (f R) N - L)
  have htri2 := norm_add_le (logMean (f R) N - P R) (P R - L)
  simp only [sub_add_sub_cancel] at htri htri2
  linarith

end LambertDigits.Digits.Laws
