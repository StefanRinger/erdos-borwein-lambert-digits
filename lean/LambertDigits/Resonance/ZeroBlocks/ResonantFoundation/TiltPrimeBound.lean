import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.TiltSecant
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ActualPrimeTails
import LambertDigits.Digits.Foundation.Vendored.Prime.MertensPrimeReciprocal

/-!
# Unconditional prime-tilt bounds from the proved elementary Mertens-I estimate

The only imported arithmetic estimate is the elementary Mertens-I theorem.
The actual finite prime sum is bounded by a convex secant. Its asymptotic
upper constant is A-1, so every fixed larger allowance is eventually valid.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset Filter
open scoped Topology Classical

noncomputable section

theorem prime_log_sum_middle_le (T z : ℕ) :
    (∑ p ∈ middleWindow T z, Real.log (p : ℝ) / p) ≤
      PrimeGapNormality.Prime.mertensPrimeLogOverSum z := by
  unfold PrimeGapNormality.Prime.mertensPrimeLogOverSum
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  · intro p hp hp'
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

theorem prime_tilt_sum_le_secant (T z : ℕ) {A : ℝ} (hA : 1 ≤ A) (hz : 2 ≤ z) :
    (∑ p ∈ middleWindow T z,
      ((p : ℝ) ^ (Real.log A / Real.log (z : ℝ) - 1) - (p : ℝ)⁻¹)) ≤
        ((A - 1) / Real.log (z : ℝ)) * (Real.log (z : ℝ) + Real.log 4 + 4) := by
  have hzr : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hcoeff : 0 ≤ (A - 1) / Real.log (z : ℝ) :=
    div_nonneg (sub_nonneg.mpr hA) (Real.log_pos hzr).le
  calc
    _ ≤ ∑ p ∈ middleWindow T z, ((A - 1) / Real.log (z : ℝ)) * (Real.log (p : ℝ) / p) := by
      apply sum_le_sum
      intro p hp
      have hpr := (mem_filter.mp hp).2
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
      have hpz : (p : ℝ) ≤ z := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
      exact rpow_tilt_term_le_secant hA hzr hp1 hpz
    _ = ((A - 1) / Real.log (z : ℝ)) *
      (∑ p ∈ middleWindow T z, Real.log (p : ℝ) / p) := (mul_sum _ _ _).symm
    _ ≤ ((A - 1) / Real.log (z : ℝ)) *
      PrimeGapNormality.Prime.mertensPrimeLogOverSum z :=
        mul_le_mul_of_nonneg_left (prime_log_sum_middle_le T z) hcoeff
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (PrimeGapNormality.Prime.mertensPrimeLogOverSum_le_log_add (by omega : 0 < z)) hcoeff

theorem prime_tilt_secant_bound_tendsto (z : ℕ → ℕ) (hz : Tendsto z atTop atTop) (A : ℝ) :
    Tendsto (fun N => ((A - 1) / Real.log (z N : ℝ)) *
      (Real.log (z N : ℝ) + Real.log 4 + 4)) atTop (𝓝 (A - 1)) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hz)
  have hh := (hlog.inv_tendsto_atTop.const_mul ((A - 1) * (Real.log 4 + 4))).const_add (A - 1)
  simp only [mul_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards [hlog.eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply] at hN
  have he : (A - 1) + (A - 1) * (Real.log 4 + 4) * (Real.log (z N : ℝ))⁻¹ =
      ((A - 1) / Real.log (z N : ℝ)) * (Real.log (z N : ℝ) + Real.log 4 + 4) := by
    field_simp [hN.ne']
    ring
  simpa only [Pi.inv_apply, Function.comp_apply] using he

theorem prime_tilt_sum_eventually_le (T z : ℕ → ℕ) (hz : Tendsto z atTop atTop)
    {A allowance : ℝ} (hA : 1 ≤ A) (hgap : A - 1 < allowance) :
    ∀ᶠ N in atTop, (∑ p ∈ middleWindow (T N) (z N),
      ((p : ℝ) ^ (Real.log A / Real.log (z N : ℝ) - 1) - (p : ℝ)⁻¹)) ≤ allowance := by
  have hh := (prime_tilt_secant_bound_tendsto z hz A).eventually_lt_const hgap
  filter_upwards [hz.eventually_ge_atTop 2, hh] with N hN hb
  exact (prime_tilt_sum_le_secant (T N) (z N) hA hN).trans hb.le

end
end LambertDigits.Digits.Foundation.Resonant
