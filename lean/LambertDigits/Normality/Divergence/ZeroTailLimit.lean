import LambertDigits.Normality.Divergence.ZeroTail
import LambertDigits.Normality.Divergence.ZeroScaleComparison
import LambertDigits.Normality.Divergence.ExponentialGeometry

/-! # Vanishing of the actual first tail exception in the resonant proof -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: app:zero-blocks (Appendix F.4), the literal ceiling cutoff
absorbs exp(4A) in the fractional geometric tail.
-/
theorem zeroSiteCount_inversePower_le_exp {a B : ℕ} (d : MStarDataDiv a)
    (hB : 2 ≤ B) (N : ℕ) :
    (((B : ℝ) ^ d.tailExponent)⁻¹) ^
      (zeroSiteCount d.P₀ B d.tailExponent N + 1) ≤
        Real.exp (-(4 * activeMass d.P₀ (N : ℝ))) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := zero_lt_one.trans hB1
  have hγ : 1 < (B : ℝ) ^ d.tailExponent :=
    Real.one_lt_rpow hB1 d.tailExponent_pos
  have hγ0 : 0 < (B : ℝ) ^ d.tailExponent := zero_lt_one.trans hγ
  have hexp := d.exp_activeScale_le_tailPadding_power hB N
  change Real.exp (4 * activeMass d.P₀ (N : ℝ)) ≤
    ((B : ℝ) ^ zeroSiteCount d.P₀ B d.tailExponent N) ^ d.tailExponent at hexp
  rw [← Real.rpow_natCast_mul hB0.le,
    mul_comm (zeroSiteCount d.P₀ B d.tailExponent N : ℝ) d.tailExponent,
    Real.rpow_mul_natCast hB0.le] at hexp
  calc
    _ ≤ (((B : ℝ) ^ d.tailExponent)⁻¹) ^
        zeroSiteCount d.P₀ B d.tailExponent N := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (inv_lt_one_of_one_lt₀ hγ).le
    _ = 1 / ((B : ℝ) ^ d.tailExponent) ^
        zeroSiteCount d.P₀ B d.tailExponent N := by rw [inv_pow, one_div]
    _ ≤ 1 / Real.exp (4 * activeMass d.P₀ (N : ℝ)) :=
      one_div_le_one_div_of_le (Real.exp_pos _) hexp
    _ = _ := by rw [one_div, Real.exp_neg]

/-- Paper: app:zero-blocks (Appendix F.4), the near part has the
paper's exp(-7A/2) decay, without any lower speed for A.
-/
theorem zeroTailNearFactor_tendsto_zero {a B : ℕ} (d : MStarDataDiv a)
    (hB : 2 ≤ B) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun N : ℕ =>
      C * Real.exp (activeMass d.P₀ (4 * (N : ℝ)) / 2) *
        (((B : ℝ) ^ d.tailExponent)⁻¹) ^
          (zeroSiteCount d.P₀ B d.tailExponent N + 1) /
            (1 - ((B : ℝ) ^ d.tailExponent)⁻¹)) atTop (𝓝 0) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hγ : 1 < (B : ℝ) ^ d.tailExponent :=
    Real.one_lt_rpow hB1 d.tailExponent_pos
  have hden : 0 < 1 - ((B : ℝ) ^ d.tailExponent)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ hγ)
  let D := C * Real.exp (1 / 2) / (1 - ((B : ℝ) ^ d.tailExponent)⁻¹)
  have hA : Tendsto (fun N : ℕ => activeMass d.P₀ (N : ℝ)) atTop atTop :=
    (activeMass_tendsto_atTop d.active_divergence).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => D * Real.exp (-((7 / 2 : ℝ) *
      activeMass d.P₀ (N : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hA.const_mul_atTop (by norm_num : (0 : ℝ) < 7 / 2))).const_mul D
  apply squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall (fun N => by positivity)
  · filter_upwards [eventually_exp_activeMass_fixed_le d.P₀
      (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 1)] with N hN
    have hpow := zeroSiteCount_inversePower_le_exp d hB N
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul hN hpow (by positivity) (by positivity)) hC
    have he : Real.exp (activeMass d.P₀ (N : ℝ) / 2) *
        Real.exp (-(4 * activeMass d.P₀ (N : ℝ))) =
          Real.exp (-((7 / 2 : ℝ) * activeMass d.P₀ (N : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ C * ((Real.exp (1 / 2) * Real.exp (activeMass d.P₀ (N : ℝ) / 2)) *
          Real.exp (-(4 * activeMass d.P₀ (N : ℝ)))) /
            (1 - ((B : ℝ) ^ d.tailExponent)⁻¹) := by
        apply div_le_div_of_nonneg_right _ hden.le
        simpa only [mul_assoc] using hmul
      _ = _ := by rw [mul_assoc, he]; dsimp only [D]; ring

/-- Paper: app:zero-blocks (Appendix F.4), the actual fractional
moment of the infinite tail tends to zero on all dyadic scales.
-/
theorem zeroTailMoment_tendsto_zero {a B : ℕ} (d : MStarDataDiv a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      (∑ n ∈ Ioc N (2 * N),
        (LambertDigits.Resonance.ZeroBlocks.absoluteFarTail B g n
          (zeroSiteCount d.P₀ B d.tailExponent N)) ^ d.tailExponent))
      atTop (𝓝 0) := by
  obtain ⟨C, T, hC, _hT, hbound⟩ := zeroTailMomentBound d hB hg
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono' atTop
      (Eventually.of_forall (fun N => show N ≤ 2 * N by omega)) tendsto_id
  have hfar := (fractionalForwardError_tendsto_zero hB1 d.tailExponent_pos T).comp h2N
  have hlim := (zeroTailNearFactor_tendsto_zero d hB hC.le).add hfar
  simp only [add_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall (fun N => mul_nonneg (by positivity)
      (sum_nonneg (fun n _ => Real.rpow_nonneg
        (LambertDigits.Resonance.ZeroBlocks.absoluteFarTail_nonneg B g n _) _)))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact hbound N _ hN

/-- Paper: thm:zero (Theorem 6.2), the actual first tail exception
has density zero for the new divergence class at every fixed threshold. -/
theorem zeroTail_bad_tendsto_zero {a B : ℕ} (d : MStarDataDiv a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      (fun n => δ ≤ LambertDigits.Resonance.ZeroBlocks.absoluteFarTail B g n
        (zeroSiteCount d.P₀ B d.tailExponent N)) N) atTop (𝓝 0) := by
  have hlim := (zeroTailMoment_tendsto_zero d hB hg).div_const (δ ^ d.tailExponent)
  simp only [zero_div] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall (fun N => by
      unfold LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      positivity)
  · exact Eventually.of_forall (fun N => zeroTailFrequency_le_moment d g N _ hδ)

#check zeroSiteCount_inversePower_le_exp
#check zeroTailNearFactor_tendsto_zero
#check zeroTailMoment_tendsto_zero
#check zeroTail_bad_tendsto_zero
#print axioms zeroSiteCount_inversePower_le_exp
#print axioms zeroTailNearFactor_tendsto_zero
#print axioms zeroTailMoment_tendsto_zero
#print axioms zeroTail_bad_tendsto_zero

end LambertDigits.Normality.Divergence
