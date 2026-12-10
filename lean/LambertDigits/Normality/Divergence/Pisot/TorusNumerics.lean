import LambertDigits.Normality.Divergence.Exponential.AtomWidth

/-! # Actual real Pisot target widths at the existing chart scales

The arithmetic window parameter is used only as a positive linear
truncation size. The actual target base β is real and is substituted
using log a · alpha = log β.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Pisot

/-- Paper: thm:J (Theorem 7.1), Appendix, and lem:targets (Lemma F.26): actual real target width or gap.
-/
theorem real_log_power_identity {a β angle : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hlog : log a * angle = log β) (ell : ℕ) :
    a ^ (-angle * (ell : ℝ)) = 1 / β ^ ell := by
  rw [Real.rpow_def_of_pos ha, ← Real.rpow_natCast β ell, Real.rpow_def_of_pos hβ,
    one_div, ← Real.exp_neg]
  congr 1
  rw [← hlog]
  ring

/-- Paper: thm:J (Theorem 7.1), Appendix, and lem:targets (Lemma F.26): actual real target width or gap.
-/
theorem real_normalized_target_bound {a β angle CT μ iota : ℝ}
    (ha : 1 < a) (hβ : 0 < β) (hlog : log a * angle = log β)
    (hCT : 0 ≤ CT) (ell : ℕ) (q : ℤ)
    (hiota : iota ≤ CT / β ^ ell)
    (hq : -angle * (ell : ℝ) + 2 * μ ≤ (q : ℝ)) :
    iota / a ^ q ≤ CT * a ^ (-2 * μ) := by
  have ha₀ : 0 < a := by linarith
  apply (div_le_iff₀ (zpow_pos ha₀ q)).mpr
  calc
    iota ≤ CT / β ^ ell := hiota
    _ = CT * a ^ (-angle * (ell : ℝ)) := by
      rw [real_log_power_identity ha₀ hβ hlog]
      ring
    _ ≤ CT * a ^ ((q : ℝ) - 2 * μ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)) hCT
    _ = (CT * a ^ (-2 * μ)) * a ^ q := by
      rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add ha₀]
      congr 2
      ring

/-- Paper: thm:J (Theorem 7.1), Appendix, and lem:targets (Lemma F.26): actual real target width or gap.
-/
theorem real_paper_width_eventually {a : ℕ} (d : MStarDataDiv a)
    {β angle κ CT C : ℝ} (hβ : 0 < β) (hlog : log (a : ℝ) * angle = log β)
    (hκ : 0 < κ) (hCT : 0 ≤ CT) (hC : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ C * ActiveParameters.cellH d Y →
      ∀ q : ℤ, ∀ iota : ℝ, iota ≤ CT / β ^ (ActiveParameters.ell d Y) →
      -angle * (ActiveParameters.ell d Y : ℝ) + 2 * ActiveParameters.mu d Y ≤ (q : ℝ) →
      (iota + atomTailAt (a : ℝ) κ (ActiveParameters.cellH d Y)
        (ActiveParameters.L0 d Y) (ActiveParameters.J d 2 Y) q) / (a : ℝ) ^ q ≤
        atomRhoMin (a : ℝ) (ActiveParameters.L0 d Y) * log a * cellWidth κ K := by
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  filter_upwards [ActiveParameters.normalized_width_le_cellWidth_eventually d
    hκ hCT hC (by decide : 2 ≤ 2)] with Y hY
  intro K hK hKH q iota hiota hq
  have hnorm := real_normalized_target_bound ha hβ hlog hCT (ActiveParameters.ell d Y) q hiota hq
  exact (atom_actual_normalized_le (by linarith : 0 < (a : ℝ)) _ _ _ q hnorm).trans (hY K hK hKH)

/-- Paper: thm:J (Theorem 7.1), Appendix, and lem:targets (Lemma F.26): actual real target width or gap.
-/
theorem real_paper_gap_eventually {a : ℕ} (d : MStarDataDiv a)
    {κ gap : ℝ} (hκ : 0 < κ) (hgap : 0 < gap) :
    ∀ᶠ Y : ℕ in atTop, ∀ q : ℤ, (q : ℝ) ≤ -4 * (ActiveParameters.cellH d Y : ℝ) →
      atomRhoMax (a : ℝ) (ActiveParameters.L0 d Y) * (a : ℝ) ^ q +
        atomTailAt (a : ℝ) κ (ActiveParameters.cellH d Y)
          (ActiveParameters.L0 d Y) (ActiveParameters.J d 2 Y) q < gap := by
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : 0 < (a : ℝ) := by linarith
  have hsmall : ∀ᶠ Y in atTop,
      5 * (a : ℝ) ^ (-(ActiveParameters.cellH d Y : ℝ)) < gap := by
    have hh := ((polynomial_power_decay ha (by norm_num : (0 : ℝ) < 1) 0).comp
      (ActiveParameters.cellH_cast_tendsto d)).const_mul 5
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul, neg_one_mul, mul_zero] using
      hh.eventually_lt_const (by simpa only [mul_zero] using hgap)
  filter_upwards [hsmall, ActiveParameters.atomNormalizedMajorant_le_eventually d κ 0
    (by norm_num) (by decide : 2 ≤ 2),
    ActiveParameters.L0_le_cellH_div_eight_eventually d,
    (ActiveParameters.cellH_tendsto d).eventually_ge_atTop 8]
      with Y hsmall hwidth hL hH
  intro q hqhi
  have hH₀ : 0 < ActiveParameters.cellH d Y := by omega
  have hHr : (8 : ℝ) ≤ ActiveParameters.cellH d Y := by exact_mod_cast hH
  have hnorm := (atom_actual_normalized_le (κ := κ) (CT := 0)
    (μ := ActiveParameters.mu d Y) (iota := 0) ha₀
    (ActiveParameters.cellH d Y) (ActiveParameters.L0 d Y)
    (ActiveParameters.J d 2 Y) q (by simp)).trans hwidth
  have hδ := cellWidth_le_one_of_pos hκ (by omega : 1 ≤ ActiveParameters.cellH d Y)
  have hp : (a : ℝ) ^ (-2 * (ActiveParameters.L0 d Y : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha.le (by
      have hL0 : (0 : ℝ) ≤ ActiveParameters.L0 d Y := by positivity
      linarith)
  have hD : cellWidth κ (ActiveParameters.cellH d Y) *
      (a : ℝ) ^ (-2 * (ActiveParameters.L0 d Y : ℝ)) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hδ hp (Real.rpow_nonneg ha₀.le _) (by norm_num : (0 : ℝ) ≤ 1)
  have htotal : atomTailAt (a : ℝ) κ (ActiveParameters.cellH d Y)
      (ActiveParameters.L0 d Y) (ActiveParameters.J d 2 Y) q ≤ 4 * (a : ℝ) ^ q := by
    apply (div_le_iff₀ (zpow_pos ha₀ q)).mp
    simpa only [zero_add] using hnorm.trans (by dsimp only [ActiveParameters.atomDelta]; nlinarith)
  have hqpow : (a : ℝ) ^ q ≤ (a : ℝ) ^ (-(ActiveParameters.cellH d Y : ℝ)) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  have hpivot : atomRhoMax (a : ℝ) (ActiveParameters.L0 d Y) * (a : ℝ) ^ q ≤
      (a : ℝ) ^ (-(ActiveParameters.cellH d Y : ℝ)) := by
    rw [atomRhoMax, ← Real.rpow_intCast, ← Real.rpow_add ha₀]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  nlinarith

end LambertDigits.Normality.Divergence.Pisot

#check LambertDigits.Normality.Divergence.Pisot.real_log_power_identity
#print axioms LambertDigits.Normality.Divergence.Pisot.real_log_power_identity

#check LambertDigits.Normality.Divergence.Pisot.real_normalized_target_bound
#print axioms LambertDigits.Normality.Divergence.Pisot.real_normalized_target_bound

#check LambertDigits.Normality.Divergence.Pisot.real_paper_width_eventually
#print axioms LambertDigits.Normality.Divergence.Pisot.real_paper_width_eventually

#check LambertDigits.Normality.Divergence.Pisot.real_paper_gap_eventually
#print axioms LambertDigits.Normality.Divergence.Pisot.real_paper_gap_eventually
