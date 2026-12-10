import LambertDigits.Primes.ShortSums.LandauLogarithm
import LambertDigits.Primes.ShortSums.LandauSum

/-! # The local Landau lemma centered at zero

The large remainder term is an established consequence of the canonical
decomposition, the relative growth bound, and the Schwarz estimate.
-/

noncomputable section
open Complex Metric Set Filter
open scoped Topology BigOperators

namespace LambertDigits.Primes.ShortSums

/-- The two Landau bounds centered at zero, with constants 4 and 5. -/
theorem landau_in_zero_point {f : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (h0 : f 0 ≠ 0)
    (hbound : ∀ z ∈ ball 0 R, ‖f z‖ ≤ Real.exp M * ‖f 0‖)
    (hleft : ∀ z ∈ ball 0 R, f z = 0 → z.re ≤ 0) :
    -(logDeriv f 0).re ≤ 4 * M / R ∧
      ∀ d : ℝ, 0 < d → d < R / 4 → f (-(d : ℂ)) = 0 →
        -(logDeriv f 0).re ≤ 5 * M / R - 1 / d := by
  have hr : 0 < R / 2 := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 (R / 2)) :=
    (hf.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (by linarith))
  have hsmall : ball (0 : ℂ) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hleftSmall : ∀ z ∈ ball 0 (R / 2), f z = 0 → z.re ≤ 0 :=
    fun z hz => hleft z (hsmall hz)
  obtain ⟨g, D, _⟩ := exists_landauDecomp hR hf h0
  have hnorm : ‖logDeriv g 0‖ ≤ 4 * M / R := by
    have hb : ∀ z ∈ sphere (0 : ℂ) (R / 2), ‖f z‖ ≤ Real.exp M * ‖f 0‖ := by
      intro z hz
      exact hbound z ((closedBall_subset_ball (by linarith : R / 2 < R))
        (sphere_subset_closedBall hz))
    have he : 2 * M / (R / 2) = 4 * M / R := by ring
    simpa only [he] using norm_logDeriv_canonicalRest_le D hr hMpos hfa h0 hb
  have hgRe : -(logDeriv g 0).re ≤ 4 * M / R :=
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans hnorm
  have hsum := zeros_sum_nonneg hfa hr h0 hleftSmall
  have heq := canonicalDecomp_logDeriv_re D hr hfa h0
  constructor
  · linarith
  · intro d hd hdr hfd
    have hpol := zeros_sum_ge_pole hfa hr h0 hleftSmall hd
      (by linarith : d < R / 2) hfd
    have hfrac : d / (R / 2) ^ (2 : ℕ) ≤ M / R := by
      calc
        _ ≤ (R / 4) / (R / 2) ^ (2 : ℕ) :=
          div_le_div_of_nonneg_right hdr.le (sq_nonneg _)
        _ = 1 / R := by field_simp; ring
        _ ≤ M / R := div_le_div_of_nonneg_right hM hR.le
    have hcombine : 4 * M / R + M / R = 5 * M / R := by ring
    linarith

#print axioms landau_in_zero_point

end LambertDigits.Primes.ShortSums
