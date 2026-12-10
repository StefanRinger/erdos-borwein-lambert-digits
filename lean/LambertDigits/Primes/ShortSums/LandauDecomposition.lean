import LambertDigits.Primes.ShortSums.LandauFactors
import Mathlib.Analysis.Complex.AbsMax

/-!
# Canonical decomposition for Landau without selecting a zero-free boundary

The radius is halved by a fixed choice. The remainder is analytic up
to the boundary because its boundary divisor is the nonnegative boundary
divisor of the original function.
-/

noncomputable section
open Complex Metric Set Filter Function
open scoped Topology BigOperators

namespace LambertDigits.Primes.ShortSums

/-- In the holomorphic case, the existing canonical decomposition
also has a holomorphic remainder on the closed circle. -/
theorem CanonicalDecomp_analytic {f g : ℂ → ℂ} {r : ℝ}
    (D : Complex.CanonicalDecomp f g r) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    AnalyticOnNhd ℂ g (closedBall 0 r) := by
  apply D.meromorphicNFOn.divisor_nonneg_iff_analyticOnNhd.mp
  intro z
  change 0 ≤ MeromorphicOn.divisor g (closedBall 0 r) z
  rw [D.divisor_eq_divisor hr]
  exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.mono sphere_subset_closedBall) z

/-- Existence of the required decomposition at the fixed radius R/2. -/
theorem exists_landauDecomp {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (h0 : f 0 ≠ 0) :
    ∃ g : ℂ → ℂ, Complex.CanonicalDecomp f g (R / 2) ∧
      AnalyticOnNhd ℂ g (closedBall 0 (R / 2)) := by
  have hr : 0 < R / 2 := by linarith
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 (R / 2)) :=
    (hf.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (by linarith))
  have hz : (0 : ℂ) ∈ closedBall 0 (R / 2) := mem_closedBall_self hr.le
  have ho : meromorphicOrderAt f 0 = 0 :=
    (hfa 0 hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h0
  have hfinite : ∀ u : closedBall (0 : ℂ) (R / 2), meromorphicOrderAt f u ≠ ⊤ :=
    (hfa.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      (Metric.isConnected_closedBall hr.le)).mp ⟨⟨0, hz⟩, by simp [ho]⟩
  obtain ⟨g, D⟩ := hfa.meromorphicOn.exists_canonicalDecomp hfinite
  exact ⟨g, D, CanonicalDecomp_analytic D hr hfa⟩

/-- The finite Blaschke component with Mathlib’s inverse factor normalization. -/
def canonicalProduct (f : ℂ → ℂ) (r : ℝ) : ℂ → ℂ :=
  ∏ᶠ a, (Complex.canonicalFactor r a) ^
    (-MeromorphicOn.divisor f (ball 0 r) a)

theorem canonical_product_eq_prod {f : ℂ → ℂ} {r : ℝ}
    (hf : MeromorphicOn f (closedBall 0 r)) :
    canonicalProduct f r = ∏ a ∈ hf.divisor_ball_support_finite.toFinset,
      (Complex.canonicalFactor r a) ^ (-MeromorphicOn.divisor f (ball 0 r) a) := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro a ha
  change a ∈ hf.divisor_ball_support_finite.toFinset
  rw [Set.Finite.mem_toFinset, Function.mem_support]
  intro he
  exact ha (by simp [he])

/-- The product is analytic at points away from the support of the divisor. -/
theorem canonical_product_analytic_at {f : ℂ → ℂ} {r : ℝ} {z : ℂ}
    (hz : z ∈ closedBall 0 r)
    (haway : ∀ a : ℂ, MeromorphicOn.divisor f (ball 0 r) a ≠ 0 → z ≠ a) :
    AnalyticAt ℂ (canonicalProduct f r) z := by
  apply analyticAt_finprod
  intro a
  by_cases ha : MeromorphicOn.divisor f (ball 0 r) a = 0
  · simp only [ha, neg_zero, zpow_zero]
    exact analyticAt_const
  have hadom := (MeromorphicOn.divisor f (ball 0 r)).supportWithinDomain ha
  exact (Complex.analyticOnNhd_canonicalFactor r a z (haway a ha)).zpow
    (Complex.canonicalFactor_ne_zero hadom hz (haway a ha))

/-- At regular points, the codiscrete product identity becomes
an identity on a whole neighborhood, making it usable for derivatives too. -/
theorem canonicalDecomp_eventuallyEq_at {f g : ℂ → ℂ} {r : ℝ} {z : ℂ}
    (D : Complex.CanonicalDecomp f g r) (hr : 0 < r)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (hz : z ∈ closedBall 0 r)
    (haway : ∀ a : ℂ, MeromorphicOn.divisor f (ball 0 r) a ≠ 0 → z ≠ a) :
    f =ᶠ[𝓝 z] canonicalProduct f r • g := by
  have hp := canonical_product_analytic_at hz haway
  have hprod := hp.smul hg
  have hperfect : Preperfect (closedBall (0 : ℂ) r) := by
    rw [← closure_ball 0 hr.ne']
    exact isOpen_ball.perfect_closure.2
  have he := hf.meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
    hprod.meromorphicAt hz hperfect D.eventuallyEq
  exact (hf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hprod.continuousAt).mp he

#print axioms CanonicalDecomp_analytic
#print axioms exists_landauDecomp
#print axioms canonicalDecomp_eventuallyEq_at

end LambertDigits.Primes.ShortSums
