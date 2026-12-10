import LambertDigits.Transcendence.LinearForms.ExtrapolationParameter
import LambertDigits.Transcendence.LinearForms.ExtrapolationNumerics

/-! # Fixed analytic threshold and order of the zero jets -/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

/-- All reserves required for scalar extrapolation, without an analytic assumption. -/
structure CWAnalyticMargins (C b : ℝ) (ν : ℕ) (B : ℝ) : Prop where
  nu_four : 4 ≤ ν
  outer_vs_Z : C * cwScale ν 7 B ≤ cwScale ν 8 B / 144
  Y_vs_Z : 90 * cwScale ν 8 B ≤ cwScale ν 9 B
  Z_large : 1000 ≤ cwScale ν 8 B
  comparison_square : 2 * (C + 13) ≤ (ν : ℝ) ^ 2
  taylor_square : 6 * (1 + |b|) ≤ (ν : ℝ) ^ 2

/-- A single natural-number choice absorbs all fixed real constants. -/
def cwAnalyticThreshold (C b : ℝ) : ℕ :=
  100 + ⌈144 * max C 0 + 2 * max (C + 13) 0 + 6 * (1 + |b|)⌉₊

theorem cw_analytic_threshold_margins (C b : ℝ) (ν : ℕ) (B : ℝ)
    (hν : cwAnalyticThreshold C b ≤ ν) (hB : 2 ≤ B) :
    CWAnalyticMargins C b ν B := by
  have hν100 : 100 ≤ ν := by unfold cwAnalyticThreshold at hν; omega
  have hνr : (100 : ℝ) ≤ ν := by exact_mod_cast hν100
  have hν1 : (1 : ℝ) ≤ ν := by linarith
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hceil := Nat.le_ceil
    (144 * max C 0 + 2 * max (C + 13) 0 + 6 * (1 + |b|))
  have hceilν :
      ⌈144 * max C 0 + 2 * max (C + 13) 0 + 6 * (1 + |b|)⌉₊ ≤ ν := by
    unfold cwAnalyticThreshold at hν
    omega
  have hsum : 144 * max C 0 + 2 * max (C + 13) 0 + 6 * (1 + |b|) ≤
      (ν : ℝ) := hceil.trans (by exact_mod_cast hceilν)
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hC : C ≤ max C 0 := le_max_left _ _
  have hCp0 : 0 ≤ max (C + 13) 0 := le_max_right _ _
  have hCp : C + 13 ≤ max (C + 13) 0 := le_max_left _ _
  have hb0 : 0 ≤ |b| := abs_nonneg b
  have hCν : 144 * C ≤ (ν : ℝ) := by linarith
  have hcompare : 2 * (C + 13) ≤ (ν : ℝ) := by linarith
  have htaylor : 6 * (1 + |b|) ≤ (ν : ℝ) := by linarith
  have hνsq : (ν : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
  have hW := cw_weight_one_le hB
  have hX : 0 ≤ cwScale ν 7 B :=
    mul_nonneg (pow_nonneg hν0 _) (by linarith)
  have hZ : 0 ≤ cwScale ν 8 B :=
    mul_nonneg (pow_nonneg hν0 _) (by linarith)
  have hZX : cwScale ν 8 B = (ν : ℝ) * cwScale ν 7 B := by unfold cwScale; ring
  have hYZ : cwScale ν 9 B = (ν : ℝ) * cwScale ν 8 B := by unfold cwScale; ring
  refine ⟨by omega, ?_, ?_, ?_, hcompare.trans hνsq, htaylor.trans hνsq⟩
  · have hm := mul_le_mul_of_nonneg_right hCν hX
    rw [hZX]
    linarith
  · rw [hYZ]
    exact mul_le_mul_of_nonneg_right (by linarith) hZ
  · have hp : (ν : ℝ) ^ 2 ≤ (ν : ℝ) ^ 8 :=
      pow_le_pow_right₀ hν1 (by decide : 2 ≤ 8)
    have hw := mul_le_mul_of_nonneg_left hW
      (show 0 ≤ (ν : ℝ) ^ 8 by positivity)
    change 1000 ≤ (ν : ℝ) ^ 8 * (1 + Real.log B)
    nlinarith

/-- The fixed threshold is chosen before B and all coefficients. -/
theorem exists_cw_analytic_threshold (C b : ℝ) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ ν : ℕ, N ≤ ν →
      ∀ B : ℝ, 2 ≤ B → CWAnalyticMargins C b ν B := by
  refine ⟨cwAnalyticThreshold C b, ?_, ?_⟩
  · unfold cwAnalyticThreshold
    omega
  · intro ν hν B hB
    exact cw_analytic_threshold_margins C b ν B hν hB

/-- Every Leibniz summand of a new target order lies in the original zero lattice. -/
theorem cw_interpolation_jet_order {T J r k m : ℕ}
    (hrk : (r + k) * 2 ^ (J + 1) < T)
    (hm : m < T / 2 ^ (J + 1)) :
    (r + m + k) * 2 ^ J < T := by
  have hp : 0 < (2 : ℕ) ^ (J + 1) := by positivity
  have hmul : m * 2 ^ (J + 1) < T :=
    (Nat.mul_lt_mul_of_pos_right hm hp).trans_le
      (Nat.div_mul_le_self T (2 ^ (J + 1)))
  have htwice : 2 * ((r + m + k) * 2 ^ J) < 2 * T := by
    calc
      2 * ((r + m + k) * 2 ^ J) =
          (r + k) * 2 ^ (J + 1) + m * 2 ^ (J + 1) := by rw [pow_succ]; ring
      _ < T + T := Nat.add_lt_add hrk hmul
      _ = 2 * T := by omega
  omega

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cw_analytic_threshold_margins
#print axioms LambertDigits.Transcendence.LinearForms.exists_cw_analytic_threshold
#print axioms LambertDigits.Transcendence.LinearForms.cw_interpolation_jet_order
