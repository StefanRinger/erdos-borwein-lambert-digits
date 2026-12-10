import LambertDigits.Primes.ShortSums.LandauNorm
import LambertDigits.Primes.ShortSums.LandauSchwarz
import LambertDigits.PrimeInputs.LargeHeightLogarithm

/-! # Normalized logarithmic derivative of the zero-free remainder -/

noncomputable section
open Complex Metric Set Filter
open scoped Topology

namespace LambertDigits.Primes.ShortSums

/-- A relative growth bound for a zero-free function gives the
Carathéodory derivative bound through its normalized holomorphic logarithm. -/
theorem norm_logDeriv_le_of_relative_bound {g : ℂ → ℂ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hne : ∀ z ∈ ball 0 r, g z ≠ 0)
    (hbound : ∀ z ∈ ball 0 r, ‖g z‖ ≤ Real.exp M * ‖g 0‖) :
    ‖logDeriv g 0‖ ≤ 2 * M / r := by
  have h0 := hne 0 (mem_ball_self hr)
  obtain ⟨F, hF, hExp, hF0⟩ := LambertDigits.PrimeInputs.exists_holomorphicLog_ball
    (c := (0 : ℂ)) (w₀ := (0 : ℂ)) hr (hg.div_const (g 0))
    (fun z hz => div_ne_zero (hne z hz) h0) (by simp [h0])
  have hRe : ∀ z ∈ ball 0 r, (F z).re ≤ M := by
    intro z hz
    have hb : ‖g z / g 0‖ ≤ Real.exp M := by
      rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr h0)).mpr (hbound z hz)
    apply Real.exp_le_exp.mp
    calc
      Real.exp (F z).re = ‖Complex.exp (F z)‖ := (Complex.norm_exp _).symm
      _ = ‖g z / g 0‖ := congrArg norm (hExp hz)
      _ ≤ Real.exp M := hb
  have hSchwarz := norm_deriv_le_of_re_le hM hr hF hRe hF0
  have hFdiff := hF.differentiableAt (ball_mem_nhds 0 hr)
  have hgdiff := hg.differentiableAt (ball_mem_nhds 0 hr)
  have he : (fun z => Complex.exp (F z)) =ᶠ[𝓝 (0 : ℂ)] (fun z => g z / g 0) :=
    eventuallyEq_of_mem (ball_mem_nhds 0 hr) (fun z hz => hExp hz)
  have hdexp : HasDerivAt (fun z => Complex.exp (F z)) (deriv F 0) 0 := by
    simpa only [hF0, Complex.exp_zero, one_mul] using hFdiff.hasDerivAt.cexp
  have hdq := hgdiff.hasDerivAt.div_const (g 0)
  have hd : deriv F 0 = logDeriv g 0 := by
    change deriv F 0 = deriv g 0 / g 0
    rw [← hdexp.deriv, ← hdq.deriv]
    exact he.deriv_eq
  rw [← hd]
  exact hSchwarz

/-- The canonical remainder costs at most 2M/r in the logarithmic derivative. -/
theorem norm_logDeriv_canonicalRest_le {f g : ℂ → ℂ} {r M : ℝ}
    (D : Complex.CanonicalDecomp f g r) (hr : 0 < r) (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (h0 : f 0 ≠ 0)
    (hbound : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ Real.exp M * ‖f 0‖) :
    ‖logDeriv g 0‖ ≤ 2 * M / r := by
  have hg := CanonicalDecomp_analytic D hr hf
  have hzero := norm_canonicalRest_zero_ge D hr hf h0
  have hmax := norm_canonicalRest_le D hr hf hbound
  apply norm_logDeriv_le_of_relative_bound hr hM
    (hg.differentiableOn.mono ball_subset_closedBall) D.ne_zero
  intro z hz
  exact (hmax z (ball_subset_closedBall hz)).trans
    (mul_le_mul_of_nonneg_left hzero (Real.exp_pos M).le)

#print axioms norm_logDeriv_le_of_relative_bound
#print axioms norm_logDeriv_canonicalRest_le

end LambertDigits.Primes.ShortSums
