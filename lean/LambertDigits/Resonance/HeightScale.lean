import LambertDigits.Resonance.HeightCost

/-! # Numerical inequalities for a logarithmic spacing -/

noncomputable section
open Real
namespace LambertDigits.Resonance.Lattice

theorem scale_power {q x δ : ℝ} (hq : 1 < q) (hx : 0 < x) :
    q ^ (-(δ / (2 * log q) * log x)) = x ^ (-(δ/2)) := by
  have hl := log_pos hq
  rw [rpow_def_of_pos (by linarith : 0 < q), rpow_def_of_pos hx]
  congr 1
  field_simp

theorem scale_room {x ε H n δ s : ℝ} (hx : 1 ≤ x) (he : 0 < ε)
    (hδ : 0 < δ) (hd : δ ≤ 1/4)
    (hbig : 8 / ε ≤ x ^ (δ/2)) (hH : ε / 4 * sqrt x ≤ H)
    (hn : 0 < n) (hn' : n ≤ 2 * x) (hs : n ^ (δ - 1/2) ≤ s) :
    1 ≤ H * x ^ (-(δ/2)) ∧ 1 ≤ s * (H * x ^ (-(δ/2))) := by
  have hp : 0 < x := by linarith
  have hu : δ - 1/2 ≤ 0 := by linarith
  have hl : x ^ (δ-1/2) / 2 ≤ s := by
    apply le_trans _ ((Real.rpow_le_rpow_of_nonpos hn hn' hu).trans hs)
    rw [Real.mul_rpow (by norm_num) hp.le, div_eq_mul_one_div, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (-1 : ℝ) ≤ δ - 1/2 by linarith)
    simpa only [Real.rpow_neg_one, one_div] using this
  have h0 : 1 ≤ x ^ (δ-1/2) / 2 * (H * x ^ (-(δ/2))) := by
    calc
      1 ≤ ε / 8 * x ^ (δ/2) := by
        linarith [(div_le_iff₀ he).mp hbig]
      _ = x ^ (δ-1/2) / 2 * (ε / 4 * sqrt x * x ^ (-(δ/2))) := by
        rw [sqrt_eq_rpow]
        conv_lhs => rw [show δ / 2 = (δ - 1/2 + 1/2) + -(δ/2) by ring]
        rw [Real.rpow_add hp, Real.rpow_add hp]
        ring
      _ ≤ _ := by gcongr
  have hH' : 0 ≤ H := le_trans (by positivity) hH
  have hs' : x ^ (δ-1/2) / 2 ≤ 1 := by
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hx hu]
  exact ⟨h0.trans (mul_le_of_le_one_left (by positivity) hs'),
    h0.trans (mul_le_mul_of_nonneg_right hl (by positivity))⟩

theorem scale_guard {q x g R D γ : ℝ} {j : ℕ} (hq : 2 ≤ q)
    (hg : 7 * x ≤ g) (hj : (j : ℝ) ≤ 6 * x)
    (hd : 0 < D) (hb : 4 * D * |γ| < q ^ x) (hr : R ≤ D * 2 ^ j) :
    q ^ (-g) * R * |γ| < 1 / 4 := by
  have hp : 0 < q := by linarith
  have hq' : 1 ≤ q := by linarith
  have hs : (2 : ℝ) ^ j ≤ q ^ (6 * x) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by norm_num) hq (Nat.cast_nonneg _)).trans
      (Real.rpow_le_rpow_of_exponent_le hq' hj)
  have hsmall : 4 * R * |γ| < q ^ g := by
    calc
      _ ≤ 4 * (D * q ^ (6*x)) * |γ| := by
        gcongr
        exact hr.trans (mul_le_mul_of_nonneg_left hs hd.le)
      _ = 4 * D * |γ| * q ^ (6*x) := by ring
      _ < q ^ x * q ^ (6*x) := mul_lt_mul_of_pos_right hb (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hp]
        exact Real.rpow_le_rpow_of_exponent_le hq' (by linarith)
  rw [Real.rpow_neg hp.le, mul_assoc, ← div_eq_inv_mul, div_lt_div_iff₀ (by positivity)
    (by norm_num)]
  linarith

end LambertDigits.Resonance.Lattice
