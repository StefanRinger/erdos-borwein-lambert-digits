import LambertDigits.Primes.ShortSums.ThreeFourOne
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Bounded remainder of the logarithmic zeta derivative at the pole

Mathlib already establishes the complex Laurent remainder as `IsBigO`.
Here it gives exactly the one-sided real estimate needed in the
Landau--three-four-one step.
-/

noncomputable section
open Complex Filter Topology

namespace LambertDigits.Primes.ShortSums

/-- To the right of the pole, the negative logarithmic zeta
derivative is bounded by the simple pole and an absolute constant. -/
theorem zeta_pole_remainder :
    ∃ C a₀ : ℝ, 0 < C ∧ 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      logDerivativeNeg riemannZeta (1 + (a : ℂ)) ≤ 1 / a + C := by
  obtain ⟨C, hC, hbound⟩ := log_deriv_riemannZeta_add_inv_sub_bounded.exists_pos
  obtain ⟨ε, hε, hεbound⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hbound.bound)
  refine ⟨C, ε / 2, hC, by positivity, ?_⟩
  intro a ha haε
  have hdist : dist (1 + (a : ℂ)) 1 < ε := by
    simp only [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha]
    linarith
  have hne : 1 + (a : ℂ) ∈ ({1} : Set ℂ)ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro heq
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at this
    linarith
  have hnorm := hεbound hdist hne
  simp only [norm_one, mul_one] at hnorm
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1
  simp only [Complex.add_re, add_sub_cancel_left, ← Complex.ofReal_inv,
    Complex.ofReal_re] at hre
  unfold logDerivativeNeg
  rw [neg_div, Complex.neg_re]
  rw [one_div]
  linarith

/-- The same estimate with the usual real variable `σ`. -/
theorem zeta_pole_remainder_sigma :
    ∃ C a₀ : ℝ, 0 < C ∧ 0 < a₀ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 1 + a₀ →
      logDerivativeNeg riemannZeta (σ : ℂ) ≤ 1 / (σ - 1) + C := by
  obtain ⟨C, a₀, hC, ha₀, h⟩ := zeta_pole_remainder
  refine ⟨C, a₀, hC, ha₀, ?_⟩
  intro σ hσ hσ₀
  have h' := h (σ - 1) (by linarith) (by linarith)
  have heq : 1 + ((σ - 1 : ℝ) : ℂ) = (σ : ℂ) := by push_cast; ring
  simpa only [heq] using h'

#print axioms zeta_pole_remainder
#print axioms zeta_pole_remainder_sigma

end LambertDigits.Primes.ShortSums
