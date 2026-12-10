import LambertDigits.Primes.ShortSums.LMidpoint
import LambertDigits.Primes.ShortSums.LandauGeometry
import LambertDigits.Primes.ShortSums.Landau
import LambertDigits.Primes.ShortSums.ZetaPoleRemainder

/-! Substituting L-functions into the established generic Landau lemma. -/
noncomputable section
open Complex
namespace LambertDigits.Primes.ShortSums

theorem neg_re_log_deriv_eq_log_derivative_neg (f : ℂ → ℂ) (z : ℂ) :
    negReLogDeriv f z = logDerivativeNeg f z := by
  simp only [negReLogDeriv, logDerivativeNeg, neg_div, Complex.neg_re]

/-- The local modulus data suffice for both required derivative
bounds. The parameter hupper is an explicit local consequence of the growth contract. -/
theorem LFunction_landau_bounds {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X γ m : ℝ}
    (hX : 10 ≤ X) (hL : 1000 ≤ Real.log X)
    (hell : 2 ≤ Real.log (Real.log X))
    (hR : landauRadius X ≤ 1 / 8)
    (hγlo : 6 * Real.log (Real.log X) - 1 ≤ |γ|)
    (hγhi : |γ| ≤ 2 * X ^ (2 : ℕ)) (hmlo : 1 ≤ m) (hmhi : m ≤ 2)
    (hupper : ∀ (ψ : DirichletCharacter ℂ q) (σ t : ℝ),
      (1 / 2 : ℝ) ≤ σ → σ ≤ 2 → 1 - landauRadius X ≤ σ →
        3 ≤ |t| → |t| ≤ 10 * X ^ (2 : ℕ) →
        ‖ψ.LFunction ⟨σ, t⟩‖ ≤ Real.exp (3 * Real.log (Real.log X))) :
    negReLogDeriv χ.LFunction (⟨1 + 7 * width X, m * γ⟩ : ℂ) ≤
        30 * Real.log (Real.log X) / landauRadius X ∧
      ∀ ρ ∈ Metric.ball (⟨1 + 7 * width X, m * γ⟩ : ℂ) (landauRadius X / 4),
        χ.LFunction ρ = 0 → ρ.im = m * γ → ρ.re < 1 + 7 * width X →
          negReLogDeriv χ.LFunction (⟨1 + 7 * width X, m * γ⟩ : ℂ) ≤
            30 * Real.log (Real.log X) / landauRadius X -
              1 / (1 + 7 * width X - ρ.re) := by
  have hX1 : 1 < X := by linarith
  have hR0 := landauRadius_pos hX1
  have hδ : 0 < width X := by unfold width; positivity
  have hδR := width_le_radius_div (show 1 ≤ Real.log X by linarith)
  let z₀ : ℂ := ⟨1 + 7 * width X, m * γ⟩
  have hgeom : ∀ z ∈ Metric.ball z₀ (landauRadius X),
      (1 / 2 : ℝ) ≤ z.re ∧ z.re ≤ 2 ∧ 1 - landauRadius X ≤ z.re ∧
        3 ≤ |z.im| ∧ |z.im| ≤ 10 * X ^ (2 : ℕ) := by
    intro z hz
    exact landau_disk_geometry hX hell hR0 hR hδ.le hδR hγlo hγhi hmlo
      (by linarith) hz
  have hgeom₂ := landau_disk_geometry (z := (⟨1 + 7 * width X, (2 * m) * γ⟩ : ℂ))
    hX hell hR0 hR hδ.le hδR hγlo hγhi
    (show 1 ≤ 2 * m by linarith) (show 2 * m ≤ 4 by linarith)
    (Metric.mem_ball_self hR0)
  have hupper₂ : ‖(χ ^ 2).LFunction (⟨1 + 7 * width X, 2 * (m * γ)⟩ : ℂ)‖ ≤
      Real.exp (3 * Real.log (Real.log X)) := by
    rw [← mul_assoc]
    exact hupper (χ ^ 2) _ _ hgeom₂.1 hgeom₂.2.1 hgeom₂.2.2.1
      hgeom₂.2.2.2.1 hgeom₂.2.2.2.2
  have hlower : Real.exp (-3 * Real.log (Real.log X)) ≤ ‖χ.LFunction z₀‖ :=
    norm_LFunction_center_lower χ hX1 hL hupper₂
  have h0 : χ.LFunction z₀ ≠ 0 := by
    apply norm_pos_iff.mp
    exact (Real.exp_pos _).trans_le hlower
  have hf : DifferentiableOn ℂ χ.LFunction (Metric.ball z₀ (landauRadius X)) := by
    intro z hz
    apply (χ.differentiableAt_LFunction z (Or.inl ?_)).differentiableWithinAt
    intro heq
    have hb := (hgeom z hz).2.2.2.1
    rw [heq] at hb
    norm_num at hb
  have hbound : ∀ z ∈ Metric.ball z₀ (landauRadius X),
      ‖χ.LFunction z‖ ≤ Real.exp (6 * Real.log (Real.log X)) * ‖χ.LFunction z₀‖ := by
    intro z hz
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hgeom z hz
    have hb := hupper χ z.re z.im h₁ h₂ h₃ h₄ h₅
    have hmul := mul_le_mul_of_nonneg_left hlower
      (Real.exp_pos (6 * Real.log (Real.log X))).le
    have hexp : Real.exp (6 * Real.log (Real.log X)) *
        Real.exp (-3 * Real.log (Real.log X)) = Real.exp (3 * Real.log (Real.log X)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp] at hmul
    exact hb.trans hmul
  have hleft : ∀ z ∈ Metric.ball z₀ (landauRadius X), χ.LFunction z = 0 →
      z.re ≤ z₀.re := by
    intro z _ hzero
    by_contra hle
    have hre : 1 < z.re := by
      have := lt_of_not_ge hle
      dsimp [z₀] at this
      linarith
    have hne : z ≠ 1 := by
      intro heq
      simp only [heq, Complex.one_re] at hre
      exact (lt_irrefl _ hre)
    exact (χ.LFunction_ne_zero_of_one_le_re (Or.inr hne) hre.le) hzero
  have hh := landau_local hR0 (show 1 ≤ 6 * Real.log (Real.log X) by linarith)
    hf h0 hbound hleft
  have heq : 5 * (6 * Real.log (Real.log X)) = 30 * Real.log (Real.log X) := by ring
  simpa only [heq, z₀] using hh

#print axioms LFunction_landau_bounds
end LambertDigits.Primes.ShortSums
