import LambertDigits.Normality.Divergence.PisotMomentBound
import LambertDigits.Normality.Divergence.DilatedMassLimit
import LambertDigits.Normality.Divergence.TailAsymptotics

/-! Literal common Pisot padding on the active scale. -/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv
variable {a : ℕ}

/-- Paper: thm:J (Theorem 7.1), the common expanding/contracting padding
    H=ceil(4 A/(η₀ cΦ)) on every natural output scale. -/
def pisotPaddingNat (d : MStarDataDiv a) (c : ℝ) (Y : ℕ) : ℕ :=
  ⌈4 * d.activeScale (Y : ℝ) / (d.tailExponent * c)⌉₊

/-- Paper: thm:J (Theorem 7.1), exact exponential decay supplied by the
    common literal padding for either spectral decay exponent. -/
theorem pisotPadding_exp_decay (d : MStarDataDiv a) {c δ : ℝ}
    (hc : 0 < c) (hcd : c ≤ δ) (Y : ℕ) :
    Real.exp (-((d.pisotPaddingNat c Y + 1 : ℕ) : ℝ) *
      (d.tailExponent * δ)) ≤ Real.exp (-4 * d.activeScale (Y : ℝ)) := by
  have hDen : 0 < d.tailExponent * c := mul_pos d.tailExponent_pos hc
  have hceil : 4 * d.activeScale (Y : ℝ) / (d.tailExponent*c) ≤
      (d.pisotPaddingNat c Y : ℝ) := Nat.le_ceil _
  have hh : 4 * d.activeScale (Y : ℝ) ≤
      ((d.pisotPaddingNat c Y + 1 : ℕ) : ℝ) * (d.tailExponent * δ) := by
    calc
      _ ≤ (d.pisotPaddingNat c Y : ℝ) * (d.tailExponent*c) :=
        (div_le_iff₀ hDen).mp hceil
      _ ≤ ((d.pisotPaddingNat c Y + 1 : ℕ) : ℝ) * (d.tailExponent*c) := by
        gcongr; exact Nat.le_succ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcd d.tailExponent_pos.le) (Nat.cast_nonneg _)
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Paper: thm:J (Theorem 7.1), the expanding geometric tail has the
    exact common active exponential bound. -/
theorem pisotPadding_forward_decay (d : MStarDataDiv a) {β c : ℝ}
    (hβ : 1 < β) (hc : 0 < c) (hcβ : c ≤ Real.log β) (Y : ℕ) :
    ((β ^ d.tailExponent)⁻¹) ^ (d.pisotPaddingNat c Y + 1) ≤
      Real.exp (-4 * d.activeScale (Y : ℝ)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [Real.rpow_def_of_pos hβ0, ← Real.exp_neg, ← Real.exp_nat_mul]
  convert d.pisotPadding_exp_decay hc hcβ Y using 1 <;> congr 1 <;> ring

/-- Paper: thm:J (Theorem 7.1), the contracting geometric tail has the
    same bound from the same common cut. -/
theorem pisotPadding_backward_decay (d : MStarDataDiv a) {ρ c : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hcρ : c ≤ -Real.log ρ) (Y : ℕ) :
    (ρ ^ d.tailExponent) ^ (d.pisotPaddingNat c Y + 1) ≤
      Real.exp (-4 * d.activeScale (Y : ℝ)) := by
  rw [Real.rpow_def_of_pos hρ, ← Real.exp_nat_mul]
  convert d.pisotPadding_exp_decay hc hcρ Y using 1 <;> congr 1 <;> ring

/-- Paper: thm:J (Theorem 7.1), the active source moment multiplied by
    the common exponential error tends to zero without a divergence rate. -/
theorem activePisotMoment_absorption (d : MStarDataDiv a) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun Y : ℕ => activePisotMoment d C (d.activeSampleSizeNat Y)
      (d.dilationNat Y) * Real.exp (-4 * d.activeScale (Y : ℝ))) atTop (𝓝 0) := by
  let C' := C * Real.exp ((Real.log 2 + 1) / 2)
  apply squeeze_zero' ?_ ?_ (d.activeExponentialAbsorption C')
  · exact Eventually.of_forall (fun Y => by unfold activePisotMoment; positivity)
  · filter_upwards [d.eventually_exp_activeScale_dilated_nat_le 4 (by norm_num),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        d.eventually_activeDilation_le_scale] with Y hexp hD
    have hA := d.activeScale_ge_two (Y : ℝ)
    have hAsq : (d.dilationNat Y : ℝ) ≤ d.activeScale (Y : ℝ) ^ (2 : ℕ) := by
      change (d.activeDilation (Y : ℝ) : ℝ) ≤ _
      nlinarith
    have hmoment : activePisotMoment d C (d.activeSampleSizeNat Y) (d.dilationNat Y) ≤
        C' * d.activeScale (Y : ℝ) ^ (2 : ℕ) *
          Real.exp (d.activeScale (Y : ℝ) / 2) := by
      unfold activePisotMoment
      calc
        _ ≤ C * d.activeScale (Y : ℝ) ^ (2 : ℕ) *
            (Real.exp ((Real.log 2 + 1)/2) * Real.exp (d.activeScale (Y : ℝ)/2)) := by
          gcongr
        _ = _ := by dsimp [C']; ring
    exact mul_le_mul_of_nonneg_right
      (hmoment.trans (le_add_of_nonneg_right (d.activeScale_pos (Y : ℝ)).le))
      (Real.exp_pos _).le

end MStarDataDiv
end LambertDigits.Normality.Divergence
