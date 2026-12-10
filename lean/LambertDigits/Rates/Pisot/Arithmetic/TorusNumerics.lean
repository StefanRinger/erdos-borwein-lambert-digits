import LambertDigits.Rates.Pisot.Arithmetic.AtomWidth
import LambertDigits.Normality.Divergence.Pisot.TorusNumerics

/-! Actual real target widths on the optimized signed arithmetic source. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Normality.Divergence.Pisot LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic

/-- Actual real target width or gap. -/
theorem real_paper_width_eventually {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding)
    {bottom : ℝ} (hbottom : 0 < bottom)
    {β angle κ CT C : ℝ} (hβ : 0 < β) (hlog : log (a : ℝ) * angle = log β)
    (hκ : 0 < κ) (hCT : 0 ≤ CT) (hC : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ C * cellH d Y →
      ∀ q : ℤ, ∀ iota : ℝ, iota ≤ CT / β ^ (ell d Y) →
      -angle * (ell d Y : ℝ) + 2 * mu d Y ≤ (q : ℝ) →
      (iota + atomTailAt (a : ℝ) κ (cellH d Y)
        (L0 d bottom Y) (multiplicativeLPrime d padding Y) q) / (a : ℝ) ^ q ≤
        atomRhoMin (a : ℝ) (L0 d bottom Y) * log a * cellWidth κ K := by
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  filter_upwards [signed_normalized_width_le_cellWidth_eventually d padding hpadding hbottom
    hκ hCT hC] with Y hY
  intro K hK hKH q iota hiota hq
  have hnorm := real_normalized_target_bound ha hβ hlog hCT (ell d Y) q hiota hq
  exact (atom_actual_normalized_le (by linarith : 0 < (a : ℝ)) _ _ _ q hnorm).trans (hY K hK hKH)

/-- Actual real target width or gap. -/
theorem real_paper_gap_eventually {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding)
    {bottom : ℝ} (hbottom : 0 < bottom)
    {κ gap : ℝ} (hκ : 0 < κ) (hgap : 0 < gap) :
    ∀ᶠ Y : ℕ in atTop, ∀ q : ℤ, (q : ℝ) ≤ -4 * (cellH d Y : ℝ) →
      atomRhoMax (a : ℝ) (L0 d bottom Y) * (a : ℝ) ^ q +
        atomTailAt (a : ℝ) κ (cellH d Y)
          (L0 d bottom Y) (multiplicativeLPrime d padding Y) q < gap := by
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : 0 < (a : ℝ) := by linarith
  have hsmall : ∀ᶠ Y in atTop,
      5 * (a : ℝ) ^ (-(cellH d Y : ℝ)) < gap := by
    have hh := ((polynomial_power_decay ha (by norm_num : (0 : ℝ) < 1) 0).comp
      (cellH_cast_tendsto d)).const_mul 5
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul, neg_one_mul, mul_zero] using
      hh.eventually_lt_const (by simpa only [mul_zero] using hgap)
  filter_upwards [hsmall, signed_atomNormalizedMajorant_le_eventually d padding hpadding hbottom.le κ 0
    (by norm_num),
    L0_le_cellH_div_eight_eventually d hbottom.le,
    (cellH_tendsto d).eventually_ge_atTop 8]
      with Y hsmall hwidth hL hH
  intro q hqhi
  have hH₀ : 0 < cellH d Y := by omega
  have hHr : (8 : ℝ) ≤ cellH d Y := by exact_mod_cast hH
  have hnorm := (atom_actual_normalized_le (κ := κ) (CT := 0)
    (μ := mu d Y) (iota := 0) ha₀
    (cellH d Y) (L0 d bottom Y)
    (multiplicativeLPrime d padding Y) q (by simp)).trans hwidth
  have hδ := cellWidth_le_one_of_pos hκ (by omega : 1 ≤ cellH d Y)
  have hp : (a : ℝ) ^ (-2 * (L0 d bottom Y : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha.le (by
      have hL0 : (0 : ℝ) ≤ L0 d bottom Y := by positivity
      linarith)
  have hD : cellWidth κ (cellH d Y) *
      (a : ℝ) ^ (-2 * (L0 d bottom Y : ℝ)) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hδ hp (Real.rpow_nonneg ha₀.le _) (by norm_num : (0 : ℝ) ≤ 1)
  have htotal : atomTailAt (a : ℝ) κ (cellH d Y)
      (L0 d bottom Y) (multiplicativeLPrime d padding Y) q ≤ 4 * (a : ℝ) ^ q := by
    apply (div_le_iff₀ (zpow_pos ha₀ q)).mp
    simpa only [zero_add] using hnorm.trans (by dsimp only [atomDelta]; nlinarith)
  have hqpow : (a : ℝ) ^ q ≤ (a : ℝ) ^ (-(cellH d Y : ℝ)) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  have hpivot : atomRhoMax (a : ℝ) (L0 d bottom Y) * (a : ℝ) ^ q ≤
      (a : ℝ) ^ (-(cellH d Y : ℝ)) := by
    rw [atomRhoMax, ← Real.rpow_intCast, ← Real.rpow_add ha₀]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  nlinarith

end LambertDigits.Rates.Pisot.Arithmetic
