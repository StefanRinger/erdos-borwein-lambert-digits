import LambertDigits.Primes.ShortSums.LandauNorm

/-! # Logarithmic derivative of the finite canonical decomposition -/

noncomputable section
open Complex Metric Set Filter Function
open scoped Topology BigOperators ComplexConjugate

namespace LambertDigits.Primes.ShortSums

theorem divisor_support_zero {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) {a : ℂ}
    (ha : MeromorphicOn.divisor f (ball 0 r) a ≠ 0) : f a = 0 := by
  have hadom := (MeromorphicOn.divisor f (ball 0 r)).supportWithinDomain ha
  by_contra hne
  have ho : meromorphicOrderAt f a = 0 :=
    (hf a (ball_subset_closedBall hadom)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne
  apply ha
  rw [MeromorphicOn.divisor_apply (hf.meromorphicOn.mono_set ball_subset_closedBall) hadom, ho]
  simp

theorem divisor_pos_at_zero {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hr : 0 < r) (h0 : f 0 ≠ 0)
    {a : ℂ} (ha : a ∈ ball 0 r) (hfa : f a = 0) :
    0 < MeromorphicOn.divisor f (ball 0 r) a := by
  have hz : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have ho0 : meromorphicOrderAt f 0 = 0 :=
    (hf 0 hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h0
  have hfin : meromorphicOrderAt f a ≠ ⊤ :=
    hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (Metric.isConnected_closedBall hr.le).isPreconnected hz (ball_subset_closedBall ha)
      (by simp [ho0])
  have hone : meromorphicOrderAt f a ≠ 0 := by
    intro he
    exact ((hf a (ball_subset_closedBall ha)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp he) hfa
  have hdne : MeromorphicOn.divisor f (ball 0 r) a ≠ 0 := by
    rw [MeromorphicOn.divisor_apply (hf.meromorphicOn.mono_set ball_subset_closedBall) ha]
    simp [WithTop.untop₀_eq_zero, hone, hfin]
  have hd0 := MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.mono ball_subset_closedBall) a
  exact lt_of_le_of_ne hd0 hdne.symm

theorem canonical_product_log_deriv_zero {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hr : 0 < r) (h0 : f 0 ≠ 0) :
    logDeriv (canonicalProduct f r) 0 =
      ∑ a ∈ hf.meromorphicOn.divisor_ball_support_finite.toFinset,
        (MeromorphicOn.divisor f (ball 0 r) a : ℂ) *
          (-(1 / a) + conj a / (r : ℂ) ^ (2 : ℕ)) := by
  let S := hf.meromorphicOn.divisor_ball_support_finite.toFinset
  have hdata (a : ℂ) (ha : a ∈ S) :
      a ∈ ball 0 r ∧ a ≠ 0 ∧ Complex.canonicalFactor r a 0 ≠ 0 ∧
        AnalyticAt ℂ (Complex.canonicalFactor r a) 0 := by
    have had : MeromorphicOn.divisor f (ball 0 r) a ≠ 0 := by
      simpa only [S, Set.Finite.mem_toFinset, Function.mem_support] using ha
    have hadom := (MeromorphicOn.divisor f (ball 0 r)).supportWithinDomain had
    have hane := divisor_ne_zero_away_zero hf hr h0 had
    exact ⟨hadom, hane.symm,
      Complex.canonicalFactor_ne_zero hadom (mem_closedBall_self hr.le) hane,
      Complex.analyticOnNhd_canonicalFactor r a 0 hane⟩
  rw [canonical_product_eq_prod hf.meromorphicOn, Finset.prod_fn]
  change logDeriv (fun z : ℂ => ∏ a ∈ S,
    Complex.canonicalFactor r a z ^ (-MeromorphicOn.divisor f (ball 0 r) a)) 0 = _
  rw [logDeriv_fun_prod (x := (0 : ℂ))
    (f := fun a z => Complex.canonicalFactor r a z ^ (-MeromorphicOn.divisor f (ball 0 r) a))
    (fun a ha => zpow_ne_zero _ (hdata a ha).2.2.1)
    (fun a ha => ((hdata a ha).2.2.2.zpow (hdata a ha).2.2.1).differentiableAt)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [logDeriv_fun_zpow (hdata a ha).2.2.2.differentiableAt,
    canonicalFactor_logDeriv_zero hr (hdata a ha).2.1]
  push_cast
  ring

/-- The real logarithmic derivative splits into a remainder and positive zero contributions. -/
theorem canonicalDecomp_logDeriv_re {f g : ℂ → ℂ} {r : ℝ}
    (D : Complex.CanonicalDecomp f g r) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (h0 : f 0 ≠ 0) :
    (logDeriv f 0).re = (logDeriv g 0).re +
      ∑ a ∈ hf.meromorphicOn.divisor_ball_support_finite.toFinset,
        (MeromorphicOn.divisor f (ball 0 r) a : ℝ) * zerosContribution r a := by
  have hg := CanonicalDecomp_analytic D hr hf
  have hz : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have haway := fun a ha => divisor_ne_zero_away_zero hf hr h0 (a := a) ha
  have he := canonicalDecomp_eventuallyEq_at D hr (hf 0 hz) (hg 0 hz) hz haway
  have hp := canonical_product_analytic_at hz haway
  have hg0 : g 0 ≠ 0 := D.ne_zero 0 (mem_ball_self hr)
  have hp0 : canonicalProduct f r 0 ≠ 0 := by
    have he0 := he.eq_of_nhds
    change f 0 = canonicalProduct f r 0 * g 0 at he0
    exact (mul_ne_zero_iff.mp (he0 ▸ h0)).1
  have hederiv := (logDeriv_congr_nhds he).eq_of_nhds
  change logDeriv f 0 = logDeriv (fun z => canonicalProduct f r z * g z) 0 at hederiv
  rw [logDeriv_fun_mul 0 hp0 hg0 hp.differentiableAt (hg 0 hz).differentiableAt,
    canonical_product_log_deriv_zero hf hr h0] at hederiv
  rw [hederiv, Complex.add_re]
  simp only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero, zerosContribution]
  ring

#print axioms divisor_pos_at_zero
#print axioms canonical_product_log_deriv_zero
#print axioms canonicalDecomp_logDeriv_re

end LambertDigits.Primes.ShortSums
