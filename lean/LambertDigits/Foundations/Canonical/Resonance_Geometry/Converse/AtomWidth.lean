import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomLimits

/-! The paper's actual normalized target interval and its strict gap. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks
open scoped Topology Classical

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

theorem logRatio_power_identity {a B : ℕ} (ha : 2 ≤ a) (hB : 2 ≤ B) (ell : ℕ) :
    (a : ℝ) ^ (-logRatio a B * (ell : ℝ)) = 1 / (B : ℝ)^ell := by
  have ha₀ : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have ha₁ : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hB₀ : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hlog := (Real.log_pos ha₁).ne'
  have hBpow : (B : ℝ)^ell = Real.exp ((ell : ℝ) * Real.log B) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB₀]
    congr 1
    ring
  rw [Real.rpow_def_of_pos ha₀, hBpow, one_div, ← Real.exp_neg]
  congr 1
  unfold logRatio
  field_simp

theorem paper_normalized_target_bound {a B : ℕ} (ha : 2 ≤ a) (hB : 2 ≤ B)
    {CT μ iota : ℝ} (hCT : 0 ≤ CT) (ell : ℕ) (q : ℤ)
    (hiota : iota ≤ CT / (B : ℝ)^ell)
    (hq : -logRatio a B * (ell : ℝ) + 2 * μ ≤ (q : ℝ)) :
    iota / (a : ℝ)^q ≤ CT * (a : ℝ)^(-2 * μ) := by
  have ha₀ : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  apply (div_le_iff₀ (zpow_pos ha₀ q)).mpr
  calc
    iota ≤ CT / (B : ℝ)^ell := hiota
    _ = CT * (a : ℝ)^(-logRatio a B * (ell : ℝ)) := by
      rw [logRatio_power_identity ha hB]
      ring
    _ ≤ CT * (a : ℝ)^((q : ℝ) - 2 * μ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha₁ (by linarith)) hCT
    _ = (CT * (a : ℝ)^(-2 * μ)) * (a : ℝ)^q := by
      rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add ha₀]
      congr 2
      ring

theorem atom_actual_normalized_le {a κ CT μ iota : ℝ} (ha : 0 < a)
    (H L₀ J : ℕ) (q : ℤ) (hiota : iota / a^q ≤ CT * a^(-2 * μ)) :
    (iota + atomTailAt a κ H L₀ J q) / a^q ≤
      atomNormalizedMajorant a κ CT μ H L₀ J := by
  have htail : atomTailAt a κ H L₀ J q / a^q = atomRhoMax a L₀ * atomTailBracket a κ H L₀ J := by
    unfold atomTailAt
    field_simp
  rw [add_div, htail, atomNormalizedMajorant]
  exact add_le_add hiota le_rfl

namespace ExponentialParameters

theorem normalized_width_le_cellWidth_eventually {a : ℕ} (d : MStarData a)
    {κ CT C : ℝ} (hκ : 0 < κ) (hCT : 0 ≤ CT) (hC : 0 < C)
    {eta : ℝ} {B : ℕ} (heta : 0 < eta) (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ C * cellH d Y →
      atomNormalizedMajorant (a : ℝ) κ CT (mu d Y) (cellH d Y) (L0 Y) (J eta B Y) ≤
        atomRhoMin (a : ℝ) (L0 Y) * Real.log a * cellWidth κ K := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : (0 : ℝ) < a := by linarith
  have hconst : 0 < Real.log a * C ^ (-1 / (2 * κ)) :=
    mul_pos (Real.log_pos ha) (Real.rpow_pos_of_pos hC _)
  have hsmall : ∀ᶠ Y in atTop,
      4 * (a : ℝ) ^ (-(L0 Y : ℝ)) ≤ Real.log a * C ^ (-1 / (2 * κ)) := by
    have hh := ((polynomial_power_decay ha (by norm_num : (0 : ℝ) < 1) 0).comp
      L0_cast_tendsto).const_mul 4
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul, neg_one_mul, mul_zero] using
      hh.eventually_le_const (by simpa only [mul_zero] using hconst)
  filter_upwards [hsmall, atomNormalizedMajorant_le_eventually d κ CT hCT heta hB,
    (cellH_tendsto d).eventually_gt_atTop 0] with Y hL hwidth hH
  intro K hK hKH
  have hKwidth := cellWidth_lower_of_cell_length_le hκ hC hH hK hKH
  have hδ : 0 ≤ cellWidth κ (cellH d Y) := (cellWidth_pos hH).le
  calc
    _ ≤ 4 * cellWidth κ (cellH d Y) * (a : ℝ)^(-2 * (L0 Y : ℝ)) := hwidth
    _ = (cellWidth κ (cellH d Y) * (a : ℝ)^(-(L0 Y : ℝ))) *
        (4 * (a : ℝ)^(-(L0 Y : ℝ))) := by
      have he : (a : ℝ)^(-2 * (L0 Y : ℝ)) =
          (a : ℝ)^(-(L0 Y : ℝ)) * (a : ℝ)^(-(L0 Y : ℝ)) := by
        rw [← Real.rpow_add ha₀]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ (cellWidth κ (cellH d Y) * (a : ℝ)^(-(L0 Y : ℝ))) *
        (Real.log a * C ^ (-1 / (2 * κ))) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hδ (Real.rpow_nonneg ha₀.le _))
    _ = atomRhoMin (a : ℝ) (L0 Y) * Real.log a *
        (C ^ (-1 / (2 * κ)) * cellWidth κ (cellH d Y)) := by unfold atomRhoMin; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hKwidth
      (mul_nonneg (Real.rpow_nonneg ha₀.le _) (Real.log_pos ha).le)

/-- Uniform over the actual integer pivot and target interval, using the
lower endpoint of the paper's selected-height window. -/
theorem paper_actual_width_eventually {a : ℕ} (d : MStarData a)
    {κ CT C : ℝ} (hκ : 0 < κ) (hCT : 0 ≤ CT) (hC : 0 < C)
    {eta : ℝ} {B : ℕ} (heta : 0 < eta) (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ C * cellH d Y →
      ∀ q : ℤ, ∀ iota : ℝ, iota ≤ CT / (B : ℝ)^(ell Y) →
      -logRatio a B * (ell Y : ℝ) + 2 * mu d Y ≤ (q : ℝ) →
      (iota + atomTailAt (a : ℝ) κ (cellH d Y) (L0 Y) (J eta B Y) q) / (a : ℝ)^q ≤
        atomRhoMin (a : ℝ) (L0 Y) * Real.log a * cellWidth κ K := by
  filter_upwards [normalized_width_le_cellWidth_eventually d hκ hCT hC heta hB] with Y hY
  intro K hK hKH q iota hiota hq
  have hnorm := paper_normalized_target_bound d.two_le_a hB hCT (ell Y) q hiota hq
  exact (atom_actual_normalized_le (by exact_mod_cast (show 0 < a by have := d.two_le_a; omega))
    _ _ _ q hnorm).trans (hY K hK hKH)

/-- The actual pivot envelope plus actual tail lies strictly below the
fixed target gap after deducting the target interval length. -/
theorem paper_actual_gap_eventually {a : ℕ} (d : MStarData a)
    {κ CT gap : ℝ} (hκ : 0 < κ) (hCT : 0 ≤ CT) (hgap : 0 < gap)
    {eta : ℝ} {B : ℕ} (heta : 0 < eta) (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ∀ q : ℤ, ∀ iota : ℝ, iota ≤ CT / (B : ℝ)^(ell Y) →
      -logRatio a B * (ell Y : ℝ) + 2 * mu d Y ≤ (q : ℝ) →
      (q : ℝ) ≤ -4 * (cellH d Y : ℝ) →
      atomRhoMax (a : ℝ) (L0 Y) * (a : ℝ)^q +
        atomTailAt (a : ℝ) κ (cellH d Y) (L0 Y) (J eta B Y) q < gap - iota := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : (0 : ℝ) < a := by linarith
  have hsmall : ∀ᶠ Y in atTop, 5 * (a : ℝ)^(-(cellH d Y : ℝ)) < gap := by
    have hh := ((polynomial_power_decay ha (by norm_num : (0 : ℝ) < 1) 0).comp
      (cellH_cast_tendsto d)).const_mul 5
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul, neg_one_mul, mul_zero] using
      hh.eventually_lt_const (by simpa only [mul_zero] using hgap)
  filter_upwards [hsmall, atomNormalizedMajorant_le_eventually d κ CT hCT heta hB,
    L0_le_cellH_div_eight_eventually d, (cellH_tendsto d).eventually_ge_atTop 8]
    with Y hsmall hwidth hL hH
  intro q iota hiota hqlo hqhi
  have hH₀ : 0 < cellH d Y := by omega
  have hHr : (8 : ℝ) ≤ cellH d Y := by exact_mod_cast hH
  have hnorm := (atom_actual_normalized_le ha₀ _ _ _ q
    (paper_normalized_target_bound d.two_le_a hB hCT (ell Y) q hiota hqlo)).trans hwidth
  have hδ := cellWidth_le_one_of_pos hκ (by omega : 1 ≤ cellH d Y)
  have hp : (a : ℝ)^(-2 * (L0 Y : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha.le (by
      have hL0 : (0 : ℝ) ≤ L0 Y := by positivity
      linarith)
  have hD : cellWidth κ (cellH d Y) * (a : ℝ)^(-2 * (L0 Y : ℝ)) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hδ hp (Real.rpow_nonneg ha₀.le _) (by norm_num : (0 : ℝ) ≤ 1)
  have htotal : iota + atomTailAt (a : ℝ) κ (cellH d Y) (L0 Y) (J eta B Y) q ≤ 4 * (a : ℝ)^q := by
    apply (div_le_iff₀ (zpow_pos ha₀ q)).mp
    exact hnorm.trans (by dsimp only [atomDelta]; nlinarith)
  have hqpow : (a : ℝ)^q ≤ (a : ℝ)^(-(cellH d Y : ℝ)) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  have hpivot : atomRhoMax (a : ℝ) (L0 Y) * (a : ℝ)^q ≤
      (a : ℝ)^(-(cellH d Y : ℝ)) := by
    rw [atomRhoMax, ← Real.rpow_intCast, ← Real.rpow_add ha₀]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  nlinarith

end ExponentialParameters

#print axioms paper_normalized_target_bound
#print axioms ExponentialParameters.paper_actual_width_eventually
#print axioms ExponentialParameters.paper_actual_gap_eventually

end LambertDigits.Resonance.Geometry.Converse
