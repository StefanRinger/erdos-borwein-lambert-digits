import LambertDigits.NumberFields.Binary.Law.UnitWindows
import LambertDigits.NumberFields.Binary.Law.UnitSums
import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.UnitSourceWindows
import LambertDigits.NumberFields.Binary.Law.UnitWindowTail

/-! # Normalized series error for the original physical U-windows -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Binary
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Binary.Law

/-- the original conditional pair interface.
-/
theorem phase_window_error_normalized (q ψ r N : ℕ) {Y : ℝ} (hY : 0 < Y)
    (f g : ℕ → ℂ) (F A R T : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hN : (N : ℝ) ≤ 6 * r * Y)
    (hs : (∑ m ∈ phasePositions q ψ Y, ‖f m - g m‖) ≤
      F * A * N * R + ((phasePositions q ψ Y).card : ℝ) * (F * T)) :
    ‖(q : ℂ) / (Y : ℂ) * ∑ m ∈ phasePositions q ψ Y, f m -
      (q : ℂ) / (Y : ℂ) * ∑ m ∈ phasePositions q ψ Y, g m‖ ≤
        (6 * r * q * F * A) * R + 2 * q * F * T := by
  have hM : ((phasePositions q ψ Y).card : ℝ) ≤ 2 * Y := by
    have hb : (phasePositions q ψ Y).card ≤ ⌊2 * Y⌋₊ :=
      (card_filter_le _ _).trans (by simp only [Nat.card_Ioc]; omega)
    exact (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
  have hh := norm_normalized_sum_sub_le q (phasePositions q ψ Y) f g hY
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  have hnear := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hN (mul_nonneg hF hA)) hR
  have hfar := mul_le_mul_of_nonneg_right hM (mul_nonneg hF hT)
  apply (mul_le_mul_of_nonneg_left (add_le_add hnear hfar) (by positivity)).trans_eq
  field_simp

namespace PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- the original conditional pair interface.
-/
def physicalFourierPrefixMean (r ψ : ℕ) (h : ℤ) (J : ℕ) (Y : ℝ) : ℂ :=
  (phasePeriod r t : ℂ) / (Y : ℂ) *
    ∑ m ∈ phasePositions (phasePeriod r t) ψ Y,
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix c
        (Ioc 0 ⌊6 * (r : ℝ) * Y⌋₊) (PartiallyActiveField.physicalHeight d r)
          (fun n => (d.unitMark n : ℝ)) J (r * m))

/-- the original conditional pair interface.
-/
theorem exists_physicalFourierPrefix_approximation (r : ℕ) (hr : 0 < r) (h : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ J ψ : ℕ, ∀ᶠ Y : ℝ in atTop,
      ‖phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
          (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) h Y -
        d.physicalFourierPrefixMean r ψ h J Y‖ ≤
          K * ((c : ℝ)⁻¹) ^ J + d.capFourierTailBound r h Y := by
  obtain ⟨A, hA, hw⟩ := d.exists_unitMark_linear_prefix
  let F : ℝ := 2 * Real.pi * |(h : ℝ)|
  let K : ℝ := 6 * r * (phasePeriod r t : ℝ) * F * A
  refine ⟨K, by dsimp [K, F]; positivity, ?_⟩
  intro J ψ
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  have hY0 : 0 < Y := by linarith
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let N := ⌊6 * (r : ℝ) * Y⌋₊
  let M := phasePositions (phasePeriod r t) ψ Y
  have hmN (m : ℕ) (hm : m ∈ M) : 2 * m ≤ N := by
    apply Nat.le_floor
    have hmY : (m : ℝ) ≤ 2 * Y :=
      (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hm).1).2).trans
        (Nat.floor_le (by positivity))
    have hm := mul_le_mul_of_nonneg_right hrR hY0.le
    push_cast
    nlinarith
  have hs := d.physical_fourier_finite_window_error_le r hr A hA.le hw J h N M hmN
  have hC : (0 : ℝ) ≤ ∏ p ∈ d.factors.S₀, d.factors.C p :=
    (by norm_num : (0 : ℝ) ≤ 1).trans
      (one_le_prod₀ (fun p hp => d.factors.one_le_C p hp))
  have hh := phase_window_error_normalized (phasePeriod r t) ψ r N hY0
    (fun m => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
      LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff))
    (fun m => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix c (Ioc 0 N)
      (PartiallyActiveField.physicalHeight d r) (fun n => (d.unitMark n : ℝ)) J (r * m)))
    F A (((c : ℝ)⁻¹) ^ J)
    (polynomialSqrtTail ((c ^ r : ℕ) : ℝ)
      (∏ p ∈ d.factors.S₀, d.factors.C p) ⌈d.factors.K⌉₊ N)
    (by dsimp [F]; positivity) hA.le (by positivity)
    (polynomialSqrtTail_nonneg hC _ _) (Nat.floor_le (by positivity)) hs
  simpa only [physicalFourierPrefixMean, phaseFourierScaleMean,
    phasePositions, capFourierTailBound, K, F, N, mul_assoc] using hh

end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
