import LambertDigits.Rates.AtomLimits
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomWidth

/-! Only the class-dependent bounds are adapted; class-free target identities
and normalized estimates are imported directly from their providers. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
open LambertDigits.Normality.Divergence
namespace LambertDigits.Rates.Arithmetic
set_option backward.isDefEq.respectTransparency false

/-- The true local target width and strict atom gap. -/
theorem normalized_width_le_cellWidth_eventually {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {bottom : ℝ} (hbottom : 0 < bottom) {κ CT C : ℝ} (hκ : 0 < κ) (hCT : 0 ≤ CT) (hC : 0 < C)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ C * cellH d Y →
      atomNormalizedMajorant (a : ℝ) κ CT (mu d Y) (cellH d Y) (L0 d bottom Y) (J d B Y) ≤
        atomRhoMin (a : ℝ) (L0 d bottom Y) * Real.log a * cellWidth κ K := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : (0 : ℝ) < a := by linarith
  have hconst : 0 < Real.log a * C ^ (-1 / (2 * κ)) :=
    mul_pos (Real.log_pos ha) (Real.rpow_pos_of_pos hC _)
  have hsmall : ∀ᶠ Y in atTop,
      4 * (a : ℝ) ^ (-(L0 d bottom Y : ℝ)) ≤ Real.log a * C ^ (-1 / (2 * κ)) := by
    have hh := ((polynomial_power_decay ha (by norm_num : (0 : ℝ) < 1) 0).comp
      (L0_cast_tendsto d hbottom)).const_mul 4
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul, neg_one_mul, mul_zero] using
      hh.eventually_le_const (by simpa only [mul_zero] using hconst)
  filter_upwards [hsmall, atomNormalizedMajorant_le_eventually d hbottom.le κ CT hCT hB,
    (cellH_tendsto d).eventually_gt_atTop 0] with Y hL hwidth hH
  intro K hK hKH
  have hKwidth := cellWidth_lower_of_cell_length_le hκ hC hH hK hKH
  have hδ : 0 ≤ cellWidth κ (cellH d Y) := (cellWidth_pos hH).le
  calc
    _ ≤ 4 * cellWidth κ (cellH d Y) * (a : ℝ)^(-2 * (L0 d bottom Y : ℝ)) := hwidth
    _ = (cellWidth κ (cellH d Y) * (a : ℝ)^(-(L0 d bottom Y : ℝ))) *
        (4 * (a : ℝ)^(-(L0 d bottom Y : ℝ))) := by
      have he : (a : ℝ)^(-2 * (L0 d bottom Y : ℝ)) =
          (a : ℝ)^(-(L0 d bottom Y : ℝ)) * (a : ℝ)^(-(L0 d bottom Y : ℝ)) := by
        rw [← Real.rpow_add ha₀]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ (cellWidth κ (cellH d Y) * (a : ℝ)^(-(L0 d bottom Y : ℝ))) *
        (Real.log a * C ^ (-1 / (2 * κ))) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hδ (Real.rpow_nonneg ha₀.le _))
    _ = atomRhoMin (a : ℝ) (L0 d bottom Y) * Real.log a *
        (C ^ (-1 / (2 * κ)) * cellWidth κ (cellH d Y)) := by unfold atomRhoMin; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hKwidth
      (mul_nonneg (Real.rpow_nonneg ha₀.le _) (Real.log_pos ha).le)

/-- The true local target width and strict atom gap. -/
theorem paper_actual_width_eventually {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {bottom : ℝ} (hbottom : 0 < bottom) {κ CT C : ℝ} (hκ : 0 < κ) (hCT : 0 ≤ CT) (hC : 0 < C)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ C * cellH d Y →
      ∀ q : ℤ, ∀ iota : ℝ, iota ≤ CT / (B : ℝ)^(ell d Y) →
      -logRatio a B * (ell d Y : ℝ) + 2 * mu d Y ≤ (q : ℝ) →
      (iota + atomTailAt (a : ℝ) κ (cellH d Y) (L0 d bottom Y) (J d B Y) q) / (a : ℝ)^q ≤
        atomRhoMin (a : ℝ) (L0 d bottom Y) * Real.log a * cellWidth κ K := by
  filter_upwards [normalized_width_le_cellWidth_eventually d hbottom hκ hCT hC hB] with Y hY
  intro K hK hKH q iota hiota hq
  have hnorm := paper_normalized_target_bound d.two_le_a hB hCT (ell d Y) q hiota hq
  exact (atom_actual_normalized_le (by exact_mod_cast (show 0 < a by have := d.two_le_a; omega))
    _ _ _ q hnorm).trans (hY K hK hKH)

/-- The true local target width and strict atom gap. -/
theorem paper_actual_gap_eventually {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {bottom : ℝ} (hbottom : 0 < bottom) {κ CT gap : ℝ} (hκ : 0 < κ) (hCT : 0 ≤ CT) (hgap : 0 < gap)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ∀ q : ℤ, ∀ iota : ℝ, iota ≤ CT / (B : ℝ)^(ell d Y) →
      -logRatio a B * (ell d Y : ℝ) + 2 * mu d Y ≤ (q : ℝ) →
      (q : ℝ) ≤ -4 * (cellH d Y : ℝ) →
      atomRhoMax (a : ℝ) (L0 d bottom Y) * (a : ℝ)^q +
        atomTailAt (a : ℝ) κ (cellH d Y) (L0 d bottom Y) (J d B Y) q < gap - iota := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : (0 : ℝ) < a := by linarith
  have hsmall : ∀ᶠ Y in atTop, 5 * (a : ℝ)^(-(cellH d Y : ℝ)) < gap := by
    have hh := ((polynomial_power_decay ha (by norm_num : (0 : ℝ) < 1) 0).comp
      (cellH_cast_tendsto d)).const_mul 5
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul, neg_one_mul, mul_zero] using
      hh.eventually_lt_const (by simpa only [mul_zero] using hgap)
  filter_upwards [hsmall, atomNormalizedMajorant_le_eventually d hbottom.le κ CT hCT hB,
    L0_le_cellH_div_eight_eventually d hbottom.le, (cellH_tendsto d).eventually_ge_atTop 8]
    with Y hsmall hwidth hL hH
  intro q iota hiota hqlo hqhi
  have hH₀ : 0 < cellH d Y := by omega
  have hHr : (8 : ℝ) ≤ cellH d Y := by exact_mod_cast hH
  have hnorm := (atom_actual_normalized_le ha₀ _ _ _ q
    (paper_normalized_target_bound d.two_le_a hB hCT (ell d Y) q hiota hqlo)).trans hwidth
  have hδ := cellWidth_le_one_of_pos hκ (by omega : 1 ≤ cellH d Y)
  have hp : (a : ℝ)^(-2 * (L0 d bottom Y : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha.le (by
      have hL0 : (0 : ℝ) ≤ L0 d bottom Y := by positivity
      linarith)
  have hD : cellWidth κ (cellH d Y) * (a : ℝ)^(-2 * (L0 d bottom Y : ℝ)) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hδ hp (Real.rpow_nonneg ha₀.le _) (by norm_num : (0 : ℝ) ≤ 1)
  have htotal : iota + atomTailAt (a : ℝ) κ (cellH d Y) (L0 d bottom Y) (J d B Y) q ≤ 4 * (a : ℝ)^q := by
    apply (div_le_iff₀ (zpow_pos ha₀ q)).mp
    exact hnorm.trans (by dsimp only [atomDelta]; nlinarith)
  have hqpow : (a : ℝ)^q ≤ (a : ℝ)^(-(cellH d Y : ℝ)) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  have hpivot : atomRhoMax (a : ℝ) (L0 d bottom Y) * (a : ℝ)^q ≤
      (a : ℝ)^(-(cellH d Y : ℝ)) := by
    rw [atomRhoMax, ← Real.rpow_intCast, ← Real.rpow_add ha₀]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  nlinarith

end LambertDigits.Rates.Arithmetic
