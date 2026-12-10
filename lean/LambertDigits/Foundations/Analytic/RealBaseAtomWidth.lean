import LambertDigits.Foundations.Analytic.RealActiveAtomWidth
import LambertDigits.Pisot.Transfer.ExchangeTorusNumerics

namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open RealCoverage
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false

/-- Paper: X:atom, the logarithmic angle for the actual real target base.
-/
def realTargetLogRatio (a : ℕ) (β : ℝ) : ℝ := Real.log β / Real.log a

/-- Paper: X:atom, positivity of the real-base logarithmic angle.
-/
theorem realTargetLogRatioPos {a : ℕ} (data : MStarDataDiv a) {β : ℝ} (hβ : 1 < β) :
    0 < realTargetLogRatio a β := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := data.two_le_a; omega)
  exact div_pos (Real.log_pos hβ) (Real.log_pos ha)

/-- Paper: X:atom, the exact real-base logarithmic identity.
-/
theorem realTargetLogRatioLog {a : ℕ} (data : MStarDataDiv a) (β : ℝ) :
    Real.log a * realTargetLogRatio a β = Real.log β := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := data.two_le_a; omega)
  unfold realTargetLogRatio
  field_simp [(Real.log_pos ha).ne']

/-- Paper: X:atom, the literal target width CT/β^L at real source Y and real target base β.
-/
theorem realBaseActiveWidthEventually {a : ℕ} (d : MStarDataDiv a)
    {κ CT C β angle : ℝ} (hκ : 0 < κ) (hCT : 0 ≤ CT) (hC : 0 < C)
    (hβ : 0 < β) (hlog : Real.log a * angle = Real.log β)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ C * cellHeight d.activeWindowMass Y →
      ∀ q : ℤ, ∀ iota : ℝ, iota ≤ CT / β^(d.activeWordLength Y) →
      -angle * (d.activeWordLength Y : ℝ) + 2 * d.activeWindowMass Y ≤ (q : ℝ) →
      (iota + atomTailAt (a : ℝ) κ (cellHeight d.activeWindowMass Y)
        (tolerance d.activeScale Y) (readLength d.activeScale Cpad Y) q) / (a : ℝ)^q ≤
        atomRhoMin (a : ℝ) (tolerance d.activeScale Y) * Real.log a * cellWidth κ K := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  filter_upwards [realActiveNormalizedWidthLeEventually d hκ hCT hC (by decide : 2 ≤ 2) hCpad] with Y hY
  intro K hK hKH q iota hiota hq
  have hnorm := LambertDigits.Pisot.Transfer.real_normalized_target_bound ha hβ hlog hCT
    (d.activeWordLength Y) q hiota hq
  exact (atom_actual_normalized_le (by linarith : 0 < (a : ℝ)) _ _ _ q hnorm).trans (hY K hK hKH)

/-- Paper: X:atom, the original pivot envelope and tail fit any fixed positive gap, independently of the real target base.
-/
theorem realBaseActiveGapEventually {a : ℕ} (d : MStarDataDiv a)
    {κ gap : ℝ} (hκ : 0 < κ) (hgap : 0 < gap)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∀ᶠ Y : ℝ in atTop, ∀ q : ℤ, (q : ℝ) ≤ -4 * (cellHeight d.activeWindowMass Y : ℝ) →
      atomRhoMax (a : ℝ) (tolerance d.activeScale Y) * (a : ℝ)^q +
        atomTailAt (a : ℝ) κ (cellHeight d.activeWindowMass Y) (tolerance d.activeScale Y) (readLength d.activeScale Cpad Y) q < gap := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : (0 : ℝ) < a := by linarith
  have hsmall : ∀ᶠ Y : ℝ in atTop, 5 * (a : ℝ)^(-(cellHeight d.activeWindowMass Y : ℝ)) < gap := by
    have hh := ((polynomial_power_decay ha (by norm_num : (0 : ℝ) < 1) 0).comp
      (cellHeightCastTendsto d.activeScale d.activeWindowMass d.activeScale_tendsto (activeMeanBounds d))).const_mul 5
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul, neg_one_mul, mul_zero] using
      hh.eventually_lt_const (by simpa only [mul_zero] using hgap)
  filter_upwards [hsmall, activeAtomNormalizedMajorantLeEventually d κ 0 (by norm_num) hCpad,
    toleranceLeCellHeightDivEightEventually d.activeScale d.activeWindowMass d.activeScale_tendsto (activeMeanBounds d), (cellHeightTendsto d.activeScale d.activeWindowMass d.activeScale_tendsto (activeMeanBounds d)).eventually_ge_atTop 8]
    with Y hsmall hwidth hL hH
  intro q hqhi
  have hH₀ : 0 < cellHeight d.activeWindowMass Y := by omega
  have hHr : (8 : ℝ) ≤ cellHeight d.activeWindowMass Y := by exact_mod_cast hH
  have hnorm := (atom_actual_normalized_le (κ := κ) (CT := 0)
    (μ := d.activeWindowMass Y) (iota := 0) ha₀
    (cellHeight d.activeWindowMass Y) (tolerance d.activeScale Y)
    (readLength d.activeScale Cpad Y) q (by simp)).trans hwidth
  have hδ := cellWidth_le_one_of_pos hκ (by omega : 1 ≤ cellHeight d.activeWindowMass Y)
  have hp : (a : ℝ)^(-2 * (tolerance d.activeScale Y : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha.le (by
      have hL0 : (0 : ℝ) ≤ tolerance d.activeScale Y := by positivity
      linarith)
  have hD : cellWidth κ (cellHeight d.activeWindowMass Y) * (a : ℝ)^(-2 * (tolerance d.activeScale Y : ℝ)) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hδ hp (Real.rpow_nonneg ha₀.le _) (by norm_num : (0 : ℝ) ≤ 1)
  have htotal : atomTailAt (a : ℝ) κ (cellHeight d.activeWindowMass Y) (tolerance d.activeScale Y) (readLength d.activeScale Cpad Y) q ≤ 4 * (a : ℝ)^q := by
    apply (div_le_iff₀ (zpow_pos ha₀ q)).mp
    simpa only [zero_add] using hnorm.trans (by nlinarith)
  have hqpow : (a : ℝ)^q ≤ (a : ℝ)^(-(cellHeight d.activeWindowMass Y : ℝ)) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  have hpivot : atomRhoMax (a : ℝ) (tolerance d.activeScale Y) * (a : ℝ)^q ≤
      (a : ℝ)^(-(cellHeight d.activeWindowMass Y : ℝ)) := by
    rw [atomRhoMax, ← Real.rpow_intCast, ← Real.rpow_add ha₀]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  nlinarith

#print axioms realTargetLogRatioPos
#print axioms realTargetLogRatioLog
#print axioms realBaseActiveWidthEventually
#print axioms realBaseActiveGapEventually
end
end LambertDigits.Foundations.Analytic
