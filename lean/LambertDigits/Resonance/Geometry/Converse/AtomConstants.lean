import LambertDigits.Resonance.Geometry.Converse.LocalCharts

/-! Literal finite numerical estimates for the local atom calculation. -/

noncomputable section
open Real

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

def atomRhoMin (a : ℝ) (L₀ : ℕ) : ℝ := a ^ (-(L₀ : ℝ))
def atomRhoMax (a : ℝ) (L₀ : ℕ) : ℝ := a ^ ((L₀ : ℝ) + 1)
def atomGap (a κ : ℝ) (H L₀ : ℕ) : ℕ :=
  ⌈Real.log (1 / cellWidth κ H) / Real.log a⌉₊ + 3 * L₀
def atomTailBracket (a κ : ℝ) (H L₀ J : ℕ) : ℝ :=
  a ^ (-(atomGap a κ H L₀ : ℝ) - 1) /
      (1 - a ^ (-(atomGap a κ H L₀ : ℝ) - 1)) +
    (J : ℝ) * a ^ (-(H : ℝ))

theorem cellWidth_pos {κ : ℝ} {H : ℕ} (hH : 0 < H) : 0 < cellWidth κ H :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hH) _

theorem cellWidth_le_one_of_pos {κ : ℝ} (hκ : 0 < κ) {H : ℕ} (hH : 1 ≤ H) :
    cellWidth κ H ≤ 1 := by
  unfold cellWidth
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hH)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

theorem literal_atomGap_power_le {a κ : ℝ} (ha : 1 < a) {H L₀ : ℕ} (hH : 0 < H) :
    a ^ ((L₀ : ℝ) - atomGap a κ H L₀) ≤
      cellWidth κ H * a ^ (-2 * (L₀ : ℝ)) := by
  have ha₀ : 0 < a := by linarith
  have hlog : 0 < Real.log a := Real.log_pos ha
  have hδ := cellWidth_pos (κ := κ) hH
  let n := ⌈Real.log (1 / cellWidth κ H) / Real.log a⌉₊
  have hceil : -Real.log (cellWidth κ H) ≤ (n : ℝ) * Real.log a := by
    calc
      _ = Real.log (1 / cellWidth κ H) := by rw [one_div, Real.log_inv]
      _ ≤ _ := (div_le_iff₀ hlog).mp
        (Nat.le_ceil (Real.log (1 / cellWidth κ H) / Real.log a))
  have hn : a ^ (-(n : ℝ)) ≤ cellWidth κ H := by
    rw [Real.rpow_def_of_pos ha₀]
    calc
      Real.exp (Real.log a * -(n : ℝ)) ≤ Real.exp (Real.log (cellWidth κ H)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = _ := Real.exp_log hδ
  have he : (L₀ : ℝ) - atomGap a κ H L₀ = -(n : ℝ) + -2 * (L₀ : ℝ) := by
    simp only [atomGap, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, n]
    ring
  rw [he, Real.rpow_add ha₀]
  exact mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg ha₀.le _)

theorem geometric_atom_ratio_le {a : ℝ} (ha : 2 ≤ a) (k : ℕ) :
    a ^ (-(k : ℝ) - 1) / (1 - a ^ (-(k : ℝ) - 1)) ≤
      2 * a ^ (-(k : ℝ) - 1) := by
  have ha₀ : 0 < a := by linarith
  let r := a ^ (-(k : ℝ) - 1)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg ha₀.le _
  have hrhalf : r ≤ 1 / 2 := by
    calc
      r ≤ a ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        have hk : (0 : ℝ) ≤ k := by positivity
        linarith)
      _ = 1 / a := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha
  have hden : 0 < 1 - r := by linarith
  apply (div_le_iff₀ hden).mpr
  nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hrhalf)]

theorem literal_selected_tail_le {a κ : ℝ} (ha : 2 ≤ a) {H L₀ : ℕ} (hH : 0 < H) :
    atomRhoMax a L₀ *
      (a ^ (-(atomGap a κ H L₀ : ℝ) - 1) /
        (1 - a ^ (-(atomGap a κ H L₀ : ℝ) - 1))) ≤
      2 * cellWidth κ H * a ^ (-2 * (L₀ : ℝ)) := by
  have ha₀ : 0 < a := by linarith
  have hratio := mul_le_mul_of_nonneg_left (geometric_atom_ratio_le ha (atomGap a κ H L₀))
    (Real.rpow_nonneg ha₀.le ((L₀ : ℝ) + 1))
  calc
    _ ≤ atomRhoMax a L₀ * (2 * a ^ (-(atomGap a κ H L₀ : ℝ) - 1)) := hratio
    _ = 2 * a ^ ((L₀ : ℝ) - atomGap a κ H L₀) := by
      unfold atomRhoMax
      rw [mul_left_comm, ← Real.rpow_add ha₀]
      congr 2
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (literal_atomGap_power_le (by linarith) hH) (by norm_num : (0 : ℝ) ≤ 2)

theorem cellWidth_lower_of_cell_length_le {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    {H K : ℕ} (hH : 0 < H) (hK : 0 < K) (hKH : (K : ℝ) ≤ C * H) :
    C ^ (-1 / (2 * κ)) * cellWidth κ H ≤ cellWidth κ K := by
  unfold cellWidth
  rw [← Real.mul_rpow hC.le (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hK) hKH
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

theorem cell_count_power_le {κ C : ℝ} (hκ : 2 ≤ κ) (hC : 0 < C)
    {H K : ℕ} (hH : 0 < H) (hK : 0 < K) (hKH : (K : ℝ) ≤ C * H) :
    (K : ℝ) * cellWidth κ K ≤
      C ^ (1 - 1 / (2 * κ)) * (H : ℝ) * cellWidth κ H := by
  have hκ₀ : 0 < κ := by linarith
  have hexp : 0 ≤ 1 - 1 / (2 * κ) := by
    have hh := (div_le_iff₀ (show 0 < 2 * κ by positivity)).mpr
      (show (1 : ℝ) ≤ 1 * (2 * κ) by linarith)
    linarith
  calc
    (K : ℝ) * cellWidth κ K = (K : ℝ) ^ (1 - 1 / (2 * κ)) := by
      unfold cellWidth
      rw [sub_eq_add_neg, Real.rpow_add (Nat.cast_pos.mpr hK), Real.rpow_one]
      congr 2
      ring
    _ ≤ (C * H) ^ (1 - 1 / (2 * κ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hKH hexp
    _ = C ^ (1 - 1 / (2 * κ)) * (H : ℝ) * cellWidth κ H := by
      rw [Real.mul_rpow hC.le (Nat.cast_nonneg _)]
      unfold cellWidth
      rw [sub_eq_add_neg, Real.rpow_add (Nat.cast_pos.mpr hH), Real.rpow_one]
      ring

/-- The literal e^7 exchange factor becomes C*delta/varrho using the
actual number f of free places. C is independent of H, K and varrho. -/
theorem paper_atom_factor_le {κ C cstar varrho f : ℝ}
    (hκ : 2 ≤ κ) (hC : 0 < C) (hcstar : 0 < cstar) (hvarrho : 0 < varrho)
    {H K : ℕ} (hH : 0 < H) (hK : 0 < K) (hKH : (K : ℝ) ≤ C * H)
    (hf : cstar * varrho * H ≤ f) :
    Real.exp 7 * (4 * (K : ℝ) * cellWidth κ K) / f ≤
      (4 * Real.exp 7 * C ^ (1 - 1 / (2 * κ)) / cstar) * cellWidth κ H / varrho := by
  have hH₀ : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hden : 0 < cstar * varrho * H := by positivity
  have hnum : 0 ≤ Real.exp 7 * (4 * (K : ℝ) * cellWidth κ K) := by
    have := (cellWidth_pos (κ := κ) hK).le
    positivity
  have hpow := cell_count_power_le hκ hC hH hK hKH
  calc
    _ ≤ Real.exp 7 * (4 * (K : ℝ) * cellWidth κ K) / (cstar * varrho * H) :=
      div_le_div_of_nonneg_left hnum hden hf
    _ ≤ Real.exp 7 * (4 * (C ^ (1 - 1 / (2 * κ)) * (H : ℝ) * cellWidth κ H)) /
        (cstar * varrho * H) := by
      apply div_le_div_of_nonneg_right _ hden.le
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4)
    _ = _ := by field_simp

#print axioms literal_atomGap_power_le
#print axioms literal_selected_tail_le
#print axioms cellWidth_lower_of_cell_length_le
#print axioms paper_atom_factor_le

end LambertDigits.Resonance.Geometry.Converse
