import LambertDigits.Resonance.HeightBudget

/-! # Cost of one pivot and a sufficient upper guard -/

noncomputable section
open Real
namespace LambertDigits.Resonance.Lattice
open LambertDigits.Profiles.Adaptive

def costConstant (Γ a : ℝ) : ℝ := exp 7 * (1 + 5 * Γ + 15 * Γ ^ 2) / a

theorem costConstant_pos {Γ a : ℝ} (hΓ : 1 ≤ Γ) (ha : 0 < a) :
    0 < costConstant Γ a := by
  have : 0 < Γ := by linarith
  unfold costConstant
  positivity

theorem Grid.cost_bound (P : Grid) {q Γ s ρ a : ℝ} (hq : 1 < q)
    (hΓ : 1 ≤ Γ) (hs : 0 < s) (hρ : 0 < ρ) (ha : 0 < a)
    (hT : P.threshold = a * ρ * P.H) (hH : 0 < P.H)
    (hx : q ^ (-P.k) ≤ 1 / (4 : ℝ)) (h0 : 1 ≤ P.H * q ^ (-P.k))
    (h1 : 1 ≤ s * (P.H * q ^ (-P.k))) :
    exp 7 * P.places q Γ s / P.threshold ≤
    costConstant Γ a / ρ * exp (-P.k * log q) := by
  have hg : 0 < Γ := by linarith
  have hp : 0 < q := by linarith
  have h2 : P.places q Γ s ≤ (1 + 5 * Γ + 15 * Γ ^ 2) * (P.H * q ^ (-P.k)) := by
    unfold places span envelope
    rw [div_div_eq_mul_div]
    calc
      _ ≤ P.H * q ^ (-P.k) + (5 * Γ + 15 * Γ ^ 2) * (P.H * q ^ (-P.k)) := by
        refine add_le_add h0 ((div_le_iff₀ hs).mpr ?_)
        linarith only [mul_le_mul_of_nonneg_left hx hg.le,
          mul_le_mul_of_nonneg_left h1 hg.le, hg]
      _ = _ := by ring
  have ht : 0 < P.threshold := by rw [hT]; positivity
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (exp_pos 7).le) ht.le).trans
  rw [hT, show exp (-P.k * log q) = q ^ (-P.k) by rw [Real.rpow_def_of_pos hp, mul_comm]]
  unfold costConstant
  have hh : (P.H : ℝ) ≠ 0 := by positivity
  apply le_of_eq
  field_simp

/-- The lower slope inequality also bounds the chosen slope from above,
by evaluating it across the full comparison interval. -/
theorem envelope_bound {ψ : ℕ → ℤ} {N n : ℕ} {w Γ C : ℝ} {s : ℕ → ℝ}
    (h : ProfileClass ψ N w Γ s) (hC : 0 < C) (hg : ∀ j, |(ψ j : ℝ)| ≤ C * 2 ^ j)
    {P : Grid} (hH : 0 < P.H) (hn : N ≤ n) (hw : 5 * (P.H : ℝ) ≤ w * sqrt n) :
    envelope P Γ (s n) ≤ (Γ ^ 2 * (2 * C + 1) + 1) * 2 ^ (n + 5 * P.H) := by
  have hΓ : 0 < Γ := by linarith [h.gammaGeOne]
  let j := n + 5 * P.H
  have hj : n < j := by dsimp [j]; omega
  have hjr : (j : ℝ) = n + 5 * (P.H : ℝ) := by dsimp [j]; push_cast; ring
  have h1 := (h.window n hn n j le_rfl hj (by linarith)).1
  have hd : variation ψ n j ≤ 2 * C * 2 ^ j :=
    (abs_sub _ _).trans (by linarith [hg n, hg j,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj.le) hC.le])
  have ha : s n * (5 * P.H) ≤ (2 * C * 2 ^ j + 1) * Γ := by
    rw [hjr, add_sub_cancel_left, div_mul_eq_mul_div] at h1
    exact (div_le_iff₀ hΓ).mp (by linarith)
  unfold envelope
  change _ ≤ (Γ ^ 2 * (2 * C + 1) + 1) * 2 ^ j
  have hpow := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)
  linarith only [mul_le_mul_of_nonneg_left ha hΓ.le, hpow,
    mul_le_mul_of_nonneg_left hpow (sq_nonneg Γ)]

end LambertDigits.Resonance.Lattice
