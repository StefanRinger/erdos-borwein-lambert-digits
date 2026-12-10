import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomScales

/-! Uniform actual local-width estimates, with N fixed before no other limit. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks
open scoped Topology Classical

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

def atomNormalizedMajorant (a κ CT μ : ℝ) (H L₀ J : ℕ) : ℝ :=
  CT * a ^ (-2 * μ) + atomRhoMax a L₀ * atomTailBracket a κ H L₀ J

def atomTailAt (a κ : ℝ) (H L₀ J : ℕ) (q : ℤ) : ℝ :=
  atomRhoMax a L₀ * a ^ q * atomTailBracket a κ H L₀ J

theorem polynomial_power_decay {a c : ℝ} (ha : 1 < a) (hc : 0 < c) (s : ℝ) :
    Tendsto (fun x : ℝ => x ^ s * a ^ (-c * x)) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (Real.log a * c)
    (mul_pos (Real.log_pos ha) hc)
  apply h.congr'
  filter_upwards with x
  rw [Real.rpow_def_of_pos (by linarith : 0 < a)]
  congr 2
  ring

theorem atom_relative_power_identity {a κ C E : ℝ} (ha : 0 < a) {H L₀ : ℕ} (hH : 0 < H) :
    (cellWidth κ H * a ^ (-2 * (L₀ : ℝ))) *
      (C * (H : ℝ) ^ (1 / (2 * κ)) * a ^ (2 * (L₀ : ℝ) + E)) = C * a ^ E := by
  have hcancel : cellWidth κ H * (H : ℝ) ^ (1 / (2 * κ)) = 1 := by
    rw [cellWidth, ← Real.rpow_add (Nat.cast_pos.mpr hH)]
    convert Real.rpow_zero (H : ℝ) using 1 <;> ring
  have hpower : a ^ (-2 * (L₀ : ℝ)) * a ^ (2 * (L₀ : ℝ) + E) = a ^ E := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  calc
    _ = C * (cellWidth κ H * (H : ℝ) ^ (1 / (2 * κ))) *
        (a ^ (-2 * (L₀ : ℝ)) * a ^ (2 * (L₀ : ℝ) + E)) := by ring
    _ = _ := by rw [hcancel, hpower]; ring

theorem atom_target_majorant_le {a κ CT μ : ℝ} (ha : 1 < a) (hCT : 0 ≤ CT)
    {H L₀ : ℕ} (hH : 1 ≤ H) (hL : (L₀ : ℝ) ≤ (H : ℝ) / 8)
    (hmu : (H : ℝ)^2 ≤ μ) :
    CT * a ^ (-2 * μ) ≤
      (cellWidth κ H * a ^ (-2 * (L₀ : ℝ))) *
        (CT * (H : ℝ) ^ (1 / (2 * κ)) * a ^ (-(H : ℝ))) := by
  have ha₀ : 0 < a := by linarith
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hexp : 2 * (L₀ : ℝ) - 2 * μ ≤ -(H : ℝ) := by
    nlinarith [sq_nonneg ((H : ℝ) - 1)]
  rw [← atom_relative_power_identity (κ := κ) ha₀ (by omega : 0 < H)]
  apply mul_le_mul_of_nonneg_left
  · apply mul_le_mul_of_nonneg_left
    · exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith [hexp])
    · positivity
  · have := (cellWidth_pos (κ := κ) (by omega : 0 < H)).le
    positivity

theorem atom_reserve_majorant_le {a κ CJ : ℝ} (ha : 1 < a) (hCJ : 0 ≤ CJ)
    {H L₀ J : ℕ} (hH : 8 ≤ H) (hL : (L₀ : ℝ) ≤ (H : ℝ) / 8)
    (hJ : (J : ℝ) ≤ CJ * (H : ℝ)^4) :
    atomRhoMax a L₀ * ((J : ℝ) * a ^ (-(H : ℝ))) ≤
      (cellWidth κ H * a ^ (-2 * (L₀ : ℝ))) *
        (CJ * (H : ℝ) ^ (4 + 1 / (2 * κ)) * a ^ (-(1 / 2 : ℝ) * H)) := by
  have ha₀ : 0 < a := by linarith
  have hH₀ : 0 < H := by omega
  have hHr : (8 : ℝ) ≤ H := by exact_mod_cast hH
  have hexp : 3 * (L₀ : ℝ) + 1 - H ≤ -(1 / 2 : ℝ) * H := by linarith
  have he : atomRhoMax a L₀ * ((J : ℝ) * a ^ (-(H : ℝ))) =
      (J : ℝ) * a ^ ((L₀ : ℝ) + 1 - H) := by
    unfold atomRhoMax
    rw [mul_left_comm, ← Real.rpow_add ha₀]
    congr 2
  rw [he, ← atom_relative_power_identity (κ := κ) ha₀ hH₀]
  apply mul_le_mul_of_nonneg_left
  · calc
      _ ≤ (CJ * (H : ℝ)^4) * (H : ℝ) ^ (1 / (2 * κ)) *
          a ^ (3 * (L₀ : ℝ) + 1 - H) := by
        gcongr
        · exact ha.le
        · ring_nf
          exact le_rfl
      _ ≤ (CJ * (H : ℝ)^4) * (H : ℝ) ^ (1 / (2 * κ)) *
          a ^ (-(1 / 2 : ℝ) * H) := by
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha.le hexp)
        positivity
      _ = _ := by
        rw [Real.rpow_add (Nat.cast_pos.mpr hH₀), Real.rpow_ofNat]
        ring
  · have := (cellWidth_pos (κ := κ) hH₀).le
    positivity

namespace ExponentialParameters

theorem atomNormalizedMajorant_le_eventually {a : ℕ} (d : MStarData a)
    (κ CT : ℝ) (hCT : 0 ≤ CT) {eta : ℝ} {B : ℕ} (heta : 0 < eta) (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop,
      atomNormalizedMajorant (a : ℝ) κ CT (mu d Y) (cellH d Y) (L0 Y) (J eta B Y) ≤
        4 * atomDelta d κ Y * (a : ℝ) ^ (-2 * (L0 Y : ℝ)) := by
  have ha : (2 : ℝ) ≤ a := by exact_mod_cast d.two_le_a
  have ha₁ : (1 : ℝ) < a := by linarith
  have htarget := ((polynomial_power_decay ha₁ (by norm_num : (0 : ℝ) < 1)
    (1 / (2 * κ))).comp (cellH_cast_tendsto d)).const_mul CT
  have hreserve := ((polynomial_power_decay ha₁ (by norm_num : (0 : ℝ) < 1 / 2)
    (4 + 1 / (2 * κ))).comp (cellH_cast_tendsto d)).const_mul (128 / d.κ₀^2)
  have htargetSmall : ∀ᶠ Y in atTop,
      CT * ((cellH d Y : ℝ) ^ (1 / (2 * κ)) * (a : ℝ) ^ (-(cellH d Y : ℝ))) ≤ 1 := by
    simpa only [mul_zero, Function.comp_apply, one_mul, neg_one_mul] using
      htarget.eventually_le_const (by norm_num : CT * 0 < (1 : ℝ))
  have hreserveSmall : ∀ᶠ Y in atTop,
      (128 / d.κ₀^2) * ((cellH d Y : ℝ) ^ (4 + 1 / (2 * κ)) *
        (a : ℝ) ^ (-(1 / 2 : ℝ) * cellH d Y)) ≤ 1 := by
    simpa only [mul_zero, Function.comp_apply] using
      hreserve.eventually_le_const (by norm_num : (128 / d.κ₀^2) * 0 < (1 : ℝ))
  filter_upwards [htargetSmall, hreserveSmall, (cellH_tendsto d).eventually_ge_atTop 8,
    L0_le_cellH_div_eight_eventually d, J_le_cellH_pow_four_eventually d heta hB]
    with Y ht hr hH hL hJ
  let Δ := cellWidth κ (cellH d Y) * (a : ℝ)^(-2 * (L0 Y : ℝ))
  have hΔ : 0 ≤ Δ := mul_nonneg (cellWidth_pos (κ := κ) (by omega)).le
    (Real.rpow_nonneg (by positivity) _)
  have hit := atom_target_majorant_le (κ := κ) ha₁ hCT (by omega) hL
    (poissonCellHeight_sq_le (mu_nonneg d Y))
  have hirt : atomRhoMax (a : ℝ) (L0 Y) *
      ((J eta B Y : ℝ) * (a : ℝ) ^ (-(cellH d Y : ℝ))) ≤ Δ := by
    apply (atom_reserve_majorant_le (κ := κ) ha₁ (by positivity) hH hL hJ).trans
    simpa only [Δ, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hr hΔ
  have hitt : CT * (a : ℝ) ^ (-2 * mu d Y) ≤ Δ := by
    apply hit.trans
    simpa only [Δ, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left ht hΔ
  have hsel := literal_selected_tail_le (κ := κ) (L₀ := L0 Y) ha (by omega : 0 < cellH d Y)
  unfold atomNormalizedMajorant atomTailBracket
  rw [mul_add]
  change CT * (a : ℝ) ^ (-2 * mu d Y) +
      (atomRhoMax (a : ℝ) (L0 Y) * _ +
        atomRhoMax (a : ℝ) (L0 Y) * ((J eta B Y : ℝ) * (a : ℝ) ^ (-(cellH d Y : ℝ)))) ≤ _
  dsimp only [Δ, atomDelta] at *
  nlinarith

end ExponentialParameters

#print axioms polynomial_power_decay
#print axioms atom_target_majorant_le
#print axioms atom_reserve_majorant_le
#print axioms ExponentialParameters.atomNormalizedMajorant_le_eventually

end LambertDigits.Resonance.Geometry.Converse
