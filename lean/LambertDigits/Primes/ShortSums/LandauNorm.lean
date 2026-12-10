import LambertDigits.Primes.ShortSums.LandauDecomposition
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Maximum principle and normalization of the canonical remainder -/

noncomputable section
open Complex Metric Set Filter Function
open scoped Topology BigOperators

namespace LambertDigits.Primes.ShortSums

theorem canonical_product_norm_sphere {f : ℂ → ℂ} {r : ℝ}
    (hf : MeromorphicOn f (closedBall 0 r)) {z : ℂ} (hz : z ∈ sphere 0 r) :
    ‖canonicalProduct f r z‖ = 1 := by
  rw [canonical_product_eq_prod hf]
  simp only [Finset.prod_apply, Pi.pow_apply, norm_prod, norm_zpow]
  apply Finset.prod_eq_one
  intro a ha
  have hadom := (MeromorphicOn.divisor f (ball 0 r)).supportWithinDomain
    (by simpa only [Set.Finite.mem_toFinset, Function.mem_support] using ha)
  rw [Complex.norm_canonicalFactor_eval_circle_eq_one hadom hz, one_zpow]

theorem divisor_ne_zero_away_zero {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hr : 0 < r) (h0 : f 0 ≠ 0)
    {a : ℂ} (ha : MeromorphicOn.divisor f (ball 0 r) a ≠ 0) : (0 : ℂ) ≠ a := by
  have ho : meromorphicOrderAt f 0 = 0 :=
    (hf 0 (mem_closedBall_self hr.le)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h0
  intro he
  subst a
  apply ha
  rw [MeromorphicOn.divisor_apply (hf.meromorphicOn.mono_set ball_subset_closedBall)
    (mem_ball_self hr), ho]
  simp

theorem norm_canonicalFactor_zero {r : ℝ} {a : ℂ}
    (hr : 0 < r) (ha : a ≠ 0) : ‖Complex.canonicalFactor r a 0‖ = r / ‖a‖ := by
  rw [Complex.canonicalFactor_apply]
  simp only [mul_zero, sub_zero, zero_sub, norm_div, norm_pow, norm_mul,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  field_simp

/-- The Blaschke component has norm at most one at the center. -/
theorem canonical_product_norm_zero_le {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hr : 0 < r) (h0 : f 0 ≠ 0) :
    ‖canonicalProduct f r 0‖ ≤ 1 := by
  rw [canonical_product_eq_prod hf.meromorphicOn]
  simp only [Finset.prod_apply, Pi.pow_apply, norm_prod, norm_zpow]
  apply Finset.prod_le_one₀
  · intro a ha
    positivity
  · intro a ha
    have had : MeromorphicOn.divisor f (ball 0 r) a ≠ 0 := by
      simpa only [Set.Finite.mem_toFinset, Function.mem_support] using ha
    have hane : a ≠ 0 := (divisor_ne_zero_away_zero hf hr h0 had).symm
    have hanorm : 0 < ‖a‖ := norm_pos_iff.mpr hane
    have har : ‖a‖ < r := by
      simpa only [mem_ball, dist_zero_right] using
        (MeromorphicOn.divisor f (ball 0 r)).supportWithinDomain had
    apply zpow_le_one_of_nonpos₀
    · rw [norm_canonicalFactor_zero hr hane]
      apply (le_div_iff₀ hanorm).mpr
      simpa using har.le
    · exact neg_nonpos.mpr
        (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.mono ball_subset_closedBall) a)

theorem norm_canonicalRest_zero_ge {f g : ℂ → ℂ} {r : ℝ}
    (D : Complex.CanonicalDecomp f g r) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (h0 : f 0 ≠ 0) : ‖f 0‖ ≤ ‖g 0‖ := by
  have hg := CanonicalDecomp_analytic D hr hf
  have hz : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have he := (canonicalDecomp_eventuallyEq_at D hr (hf 0 hz) (hg 0 hz) hz
    (fun _ ha => divisor_ne_zero_away_zero hf hr h0 ha)).eq_of_nhds
  change f 0 = canonicalProduct f r 0 * g 0 at he
  rw [he, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (canonical_product_norm_zero_le hf hr h0)

/-- The maximum principle controls the remainder by the boundary values of f. -/
theorem norm_canonicalRest_le {f g : ℂ → ℂ} {r C : ℝ}
    (D : Complex.CanonicalDecomp f g r) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hbound : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ C) :
    ∀ z ∈ closedBall 0 r, ‖g z‖ ≤ C := by
  have hg := CanonicalDecomp_analytic D hr hf
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.differentiableOn.diffContOnCl_ball subset_rfl) ?_
    (by simpa only [closure_ball (0 : ℂ) hr.ne'] using hz)
  intro w hw
  have hws := frontier_ball_subset_sphere hw
  have hwc := sphere_subset_closedBall hws
  have haway : ∀ a : ℂ, MeromorphicOn.divisor f (ball 0 r) a ≠ 0 → w ≠ a := by
    intro a ha he
    have had := (MeromorphicOn.divisor f (ball 0 r)).supportWithinDomain ha
    subst a
    have hnlt : ‖w‖ < r := by simpa only [mem_ball, dist_zero_right] using had
    have hneq : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hws
    linarith
  have he := (canonicalDecomp_eventuallyEq_at D hr (hf w hwc) (hg w hwc) hwc haway).eq_of_nhds
  change f w = canonicalProduct f r w * g w at he
  have heNorm := congrArg norm he
  rw [norm_mul, canonical_product_norm_sphere D.meromorphicOn hws, one_mul] at heNorm
  exact heNorm ▸ hbound w hws

#print axioms canonical_product_norm_sphere
#print axioms canonical_product_norm_zero_le
#print axioms norm_canonicalRest_le
#print axioms norm_canonicalRest_zero_ge

end LambertDigits.Primes.ShortSums
