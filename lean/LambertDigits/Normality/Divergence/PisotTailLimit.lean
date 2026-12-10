import LambertDigits.Normality.Divergence.PisotParameters

/-! Vanishing of the literal common-cut active matrix error budget. -/
noncomputable section
open Filter LambertDigits.Pisot.Transfer
open scoped Topology
namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv
variable {a : ℕ}

/-- Paper: lem:truncation (Lemma A.12), active moments times any one
    of the two literal geometric cutoffs tend to zero. -/
theorem pisotGeometricMoment_tendsto_zero (d : MStarDataDiv a) {C r c : ℝ}
    (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcut : ∀ Y : ℕ, r ^ (d.pisotPaddingNat c Y + 1) ≤
      Real.exp (-4*d.activeScale (Y : ℝ))) :
    Tendsto (fun Y : ℕ =>
      activePisotMoment d C (d.activeSampleSizeNat Y) (d.dilationNat Y) *
        r ^ (d.pisotPaddingNat c Y + 1) / (1-r)) atTop (𝓝 0) := by
  have hlim := (d.activePisotMoment_absorption hC).div_const (1-r)
  simp only [zero_div] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall (fun Y => by unfold activePisotMoment; positivity)
  · exact Eventually.of_forall (fun Y =>
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcut Y) (by unfold activePisotMoment; positivity))
        (sub_pos.mpr hr1).le)

/-- Paper: lem:truncation (Lemma A.12), the linear far-field kernel
    vanishes on the exact integer sample without an active-divergence rate. -/
theorem pisotFarTail_tendsto_zero (d : MStarDataDiv a) {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun Y : ℕ =>
      natTail (fun j : ℕ => ((j : ℝ)+1) *
        (Real.sqrt ((β ^ d.tailExponent)⁻¹)) ^ j) (d.activeSampleSizeNat Y))
      atTop (𝓝 0) := by
  have hpow : 1 < β ^ d.tailExponent := Real.one_lt_rpow hβ d.tailExponent_pos
  have hr0 : 0 < (β ^ d.tailExponent)⁻¹ := inv_pos.mpr (zero_lt_one.trans hpow)
  have hr1 : (β ^ d.tailExponent)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow
  have hnorm : ‖Real.sqrt ((β ^ d.tailExponent)⁻¹)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_lt_sqrt hr0.le hr1
  exact (natTail_tendsto_zero (summable_linear_geometric hnorm)).comp
    d.activeSampleSizeNat_tendsto

end MStarDataDiv

/-- Paper: lem:truncation (Lemma A.12), the full displayed expanding,
    far-field and contracting error bound with one common actual cut. -/
def pisotTruncationMajorant {a q : ℕ} (d : MStarDataDiv a)
    (β B ρ c C₁ C₂ : ℝ) (v : Fin q → ℝ) (Y : ℕ) : ℝ :=
  ‖v‖ ^ d.tailExponent *
    (activePisotMoment d C₁ (d.activeSampleSizeNat Y) (d.dilationNat Y) *
      ((β ^ d.tailExponent)⁻¹) ^ (d.pisotPaddingNat c Y + 1) /
        (1 - (β ^ d.tailExponent)⁻¹) +
      (2*C₂*(β ^ d.tailExponent)⁻¹) *
        natTail (fun j : ℕ => ((j : ℝ)+1) *
          (Real.sqrt ((β ^ d.tailExponent)⁻¹)) ^ j) (d.activeSampleSizeNat Y)) +
    activePisotMoment d C₁ (d.activeSampleSizeNat Y) (d.dilationNat Y) *
      B ^ d.tailExponent *
      ((ρ ^ d.tailExponent) ^ (d.pisotPaddingNat c Y + 1) /
        (1 - ρ ^ d.tailExponent))

/-- Paper: thm:J (Theorem 7.1), the actual full common-cut matrix error
    budget tends to zero on every natural output scale. -/
theorem pisotTruncationMajorant_tendsto_zero {a q : ℕ} (d : MStarDataDiv a)
    {β B ρ c C₁ C₂ : ℝ} (v : Fin q → ℝ)
    (hβ : 1 < β) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    (hC₁ : 0 ≤ C₁) :
    Tendsto (pisotTruncationMajorant d β B ρ c C₁ C₂ v) atTop (𝓝 0) := by
  have hβpow : 1 < β ^ d.tailExponent := Real.one_lt_rpow hβ d.tailExponent_pos
  have hf := d.pisotGeometricMoment_tendsto_zero hC₁
    (inv_nonneg.mpr (Real.rpow_nonneg (zero_lt_one.trans hβ).le _))
    (inv_lt_one_of_one_lt₀ hβpow) (d.pisotPadding_forward_decay hβ hc hcβ)
  have hb := d.pisotGeometricMoment_tendsto_zero hC₁
    (Real.rpow_nonneg hρ0.le _) (Real.rpow_lt_one hρ0.le hρ1 d.tailExponent_pos)
    (d.pisotPadding_backward_decay hρ0 hc hcρ)
  have hfar := (d.pisotFarTail_tendsto_zero hβ).const_mul (2*C₂*(β ^ d.tailExponent)⁻¹)
  have hh := ((hf.add hfar).const_mul (‖v‖ ^ d.tailExponent)).add
    (hb.mul_const (B ^ d.tailExponent))
  simp only [mul_zero, zero_mul, add_zero] at hh
  apply hh.congr
  intro Y
  unfold pisotTruncationMajorant
  ring

#print axioms MStarDataDiv.pisotGeometricMoment_tendsto_zero
#print axioms MStarDataDiv.pisotFarTail_tendsto_zero
#print axioms pisotTruncationMajorant_tendsto_zero
end LambertDigits.Normality.Divergence
