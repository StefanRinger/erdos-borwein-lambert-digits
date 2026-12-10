import LambertDigits.Primes.ShortSums.LLandau
import LambertDigits.Primes.ShortSums.LandauAlgebra

/-! Landau, 341, the zeta pole remainder, and all scale calculations are
established. The only number-theoretic hypothesis in this file is the
explicit contract `lFunctionGrowth`.
-/
noncomputable section
open Filter Complex
open scoped Topology
namespace LambertDigits.Primes.ShortSums

private theorem complex_mk_eq_add (σ t : ℝ) :
    (⟨σ, t⟩ : ℂ) = (σ : ℂ) + I * (t : ℂ) := by
  apply Complex.ext <;> simp

theorem LFunction_ne_zero_box_of_data {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X P t : ℝ} {s : ℂ}
    (hX : 10 ≤ X) (hL : 1000 ≤ Real.log X)
    (hell : 2 ≤ Real.log (Real.log X))
    (hR : landauRadius X ≤ 1 / 8)
    (hellX : 4 * Real.log (Real.log X) + 1 ≤ X ^ (2 : ℕ))
    (hbudget : width X *
      (5 * (30 * Real.log (Real.log X) / landauRadius X) + 3 * P) < 1 / 14)
    (hpol : logDerivativeNeg riemannZeta ((1 + 7 * width X : ℝ) : ℂ) ≤
      1 / (7 * width X) + P)
    (hupper : ∀ (ψ : DirichletCharacter ℂ q) (σ u : ℝ),
      (1 / 2 : ℝ) ≤ σ → σ ≤ 2 → 1 - landauRadius X ≤ σ →
        3 ≤ |u| → |u| ≤ 10 * X ^ (2 : ℕ) →
        ‖ψ.LFunction ⟨σ, u⟩‖ ≤ Real.exp (3 * Real.log (Real.log X)))
    (htlo : 10 * Real.log (Real.log X) ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ))
    (hsre : 1 - width X ≤ s.re)
    (hsim : |s.im + t| ≤ 4 * Real.log (Real.log X) + 1) :
    χ.LFunction s ≠ 0 := by
  have hX1 : 1 < X := by linarith
  have hδ : 0 < width X := by unfold width; positivity
  have hδR := width_le_radius_div (show 1 ≤ Real.log X by linarith)
  obtain ⟨hγlo, hγhi⟩ := box_height_bounds htlo hthi hellX hsim
  have hne1 : s ≠ 1 := by
    intro heq
    rw [heq] at hγlo
    norm_num only [Complex.one_im, abs_zero] at hγlo
    linarith
  intro hzero
  have hslt : s.re < 1 := by
    by_contra h
    exact (χ.LFunction_ne_zero_of_one_le_re (Or.inr hne1) (le_of_not_gt h)) hzero
  have hσ : 1 < 1 + 7 * width X := by linarith
  have hbounds₁ := LFunction_landau_bounds χ hX hL hell hR hγlo hγhi
    (m := 1) (by norm_num) (by norm_num) hupper
  have hbounds₂ := LFunction_landau_bounds (χ ^ 2) hX hL hell hR hγlo hγhi
    (m := 2) (by norm_num) (by norm_num) hupper
  simp only [one_mul] at hbounds₁
  have hball : s ∈ Metric.ball (⟨1 + 7 * width X, s.im⟩ : ℂ) (landauRadius X / 4) :=
    near_zero_in_landau_disk (landauRadius_pos hX1) hδ hδR hsre hslt.le
  have h₁ := hbounds₁.2 s hball hzero rfl (by linarith)
  have h₂ := hbounds₂.1
  have h341 := three_four_one_log_derivative χ hσ s.im
  have h341' : 0 ≤
      3 * negReLogDeriv riemannZeta ((1 + 7 * width X : ℝ) : ℂ) +
      4 * negReLogDeriv χ.LFunction (⟨1 + 7 * width X, s.im⟩ : ℂ) +
      negReLogDeriv (χ ^ 2).LFunction (⟨1 + 7 * width X, 2 * s.im⟩ : ℂ) := by
    simpa only [neg_re_log_deriv_eq_log_derivative_neg, complex_mk_eq_add] using h341
  apply landau341_contradiction hδ
    (show 0 < 1 + 7 * width X - s.re by linarith)
    (show 1 + 7 * width X - s.re ≤ 8 * width X by linarith)
    ?_ h₁ h₂ h341' hbudget
  simpa only [neg_re_log_deriv_eq_log_derivative_neg] using hpol

/-- The box height eventually fits within the quadratic total height. -/
theorem eventually_loglog_height :
    ∀ᶠ X : ℝ in atTop, 4 * Real.log (Real.log X) + 1 ≤ X ^ (2 : ℕ) := by
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with X hX
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have h₁ := Real.log_le_sub_one_of_pos hL0
  have h₂ := Real.log_le_sub_one_of_pos hX0
  nlinarith [sq_nonneg (X - 10)]

/-- The full uniform box from exactly the explicit growth component.
No Khale or GRH assumption occurs in the theorem statement or proof. -/
theorem eventually_nullfree_box_of_growth (hW : lFunctionGrowth) :
    ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q], 1 ≤ q →
        (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
          10 * Real.log (Real.log X) ≤ |t| → |t| ≤ X ^ (2 : ℕ) →
          ∀ s : ℂ, 1 - width X ≤ s.re →
            |s.im + t| ≤ 4 * Real.log (Real.log X) + 1 → χ.LFunction s ≠ 0 := by
  obtain ⟨P, a₀, hP, ha₀, hpol⟩ := zeta_pole_remainder_sigma
  have hsmall : ∀ᶠ X : ℝ in atTop, 7 * width X ≤ a₀ :=
    ((width_tendsto_zero.const_mul (7 : ℝ)).eventually_lt_const
      (by simpa using ha₀)).mono (fun _ h => h.le)
  have hRsmall : ∀ᶠ X : ℝ in atTop, landauRadius X ≤ 1 / 8 :=
    (landauRadius_tendsto_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8)).mono
      (fun _ h => h.le)
  have hellarge := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  filter_upwards [eventually_LFunction_growth_local hW,
    eventually_ge_atTop (10 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1000,
    hellarge, hRsmall, eventually_loglog_height, eventually_landauBudget 5 P, hsmall]
    with X hupper hX hL hell hR hellX hbudget hsmallX
  intro q _ hq hqQ χ t htlo hthi s hsre hsim
  have hδ : 0 < width X := by unfold width; positivity
  have hpolX := hpol (1 + 7 * width X) (by linarith) (by linarith)
  have hpolX' : logDerivativeNeg riemannZeta ((1 + 7 * width X : ℝ) : ℂ) ≤
      1 / (7 * width X) + P := by simpa only [add_sub_cancel_left] using hpolX
  apply LFunction_ne_zero_box_of_data χ hX hL hell hR hellX ?_ hpolX'
    (hupper q hq hqQ) htlo hthi hsre hsim
  convert hbudget using 1; ring

#print axioms LFunction_ne_zero_box_of_data
#print axioms eventually_nullfree_box_of_growth
end LambertDigits.Primes.ShortSums
