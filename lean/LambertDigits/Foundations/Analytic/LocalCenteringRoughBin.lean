import LambertDigits.Foundations.Analytic.LocalCenteringRough
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QuantitativeFinalWindows
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.RoughShiftEndpoints

/-! Adapted from `LambertDigits.ThirdParty.Arithmetic/NumberTheory/TwoPoint/Bounds/QuantitativeRoughBins.lean` in the imported arithmetic library (Apache-2.0)

# A phased rough estimate on a real logarithmic bin

 localized SI version. The origin is exactly Y=x*M. A nonempty
removed supply gives M≥1, so the floor lower bound uses only the
existing long x scale. No SI input at the rounded-down origin is assumed.
-/

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Construction

open Finset Filter
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:parametric, SI is only required for a nonempty actual centering piece, at its one consumed pair.
-/
theorem localPhasedRoughRealBin :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (f g : ℕ → ℂ), OneBounded f → OneBounded g →
      ∀ (h ℓ : ℕ), ∀ [NeZero ℓ], ∀ (b : ZMod ℓ) (x B₀ η M : ℝ)
        (Z : Finset ℕ),
      Real.exp (L ^ (1000 : ℝ)) ≤ x → 0 ≤ B₀ → 0 < η → η < Real.log 2 →
      0 < h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      (∀ z ∈ Z, M ≤ (z : ℝ) ∧ (z : ℝ) ≤ Real.exp η * M ∧
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
        (z : ℝ) ≤ Real.exp (2 * L) ∧
        HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z) →
      (Z.Nonempty →
        ((∀ α : ℝ, originalShortIntervalSum f (Nat.ceil M) (x * M) α ≤
            B₀ * (x * M) * (Nat.ceil M : ℝ) * L ^ (-4 / 5 : ℝ)) ∨
          (∀ α : ℝ, originalShortIntervalSum g (Nat.ceil M) (x * M) α ≤
            B₀ * (x * M) * (Nat.ceil M : ℝ) * L ^ (-4 / 5 : ℝ)))) →
      ‖positivePrefix (phasedRoughProfile f g ℓ b Z h) ⌊x * M⌋₊ /
        ((x * M : ℝ) : ℂ)‖ ≤
        (ℓ : ℝ) * C_R * (1 + B₀) * (2 * (h : ℝ) + 1) * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨C_R, hC_R, hrough⟩ := localPhasedRoughAt
  refine ⟨C_R, hC_R, ?_⟩
  filter_upwards [hrough, eventually_ge_atTop (10 : ℝ)] with L hrough hL
  intro f g hf hg h ℓ _ b x B₀ η M Z hx hB₀ hη hηlog hhpos hh hZ hsi
  have hLone : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hxp : 0 < x := (Real.exp_pos _).trans_le hx
  have hηone : η ≤ 1 := by
    have hlog := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have heηtwo : Real.exp η < 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
      Real.exp_lt_exp.mpr hηlog
  by_cases hne : Z.Nonempty
  · have hsip := hsi hne
    obtain ⟨z₀, hz₀⟩ := hne
    have hzdata := hZ z₀ hz₀
    have hMone : 1 ≤ M := by
      have hpow : 1 ≤ L ^ (199 / 200 : ℝ) := Real.one_le_rpow hLone (by norm_num)
      have heη := Real.exp_le_exp.mpr (hηone.trans hpow)
      have hh := heη.trans (hzdata.2.2.1.trans hzdata.2.1)
      nlinarith [Real.exp_pos η]
    have hMp : 0 < M := zero_lt_one.trans_le hMone
    have hMtwice : Real.exp η * M < 2 * M :=
      mul_lt_mul_of_pos_right heηtwo hMp
    have hxY : x ≤ x * M := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hMone hxp.le
    have hKtwo : 2 ≤ L ^ (1000 : ℝ) := by
      have hh := Real.rpow_le_rpow_of_exponent_le hLone
        (show (1 : ℝ) ≤ 1000 by norm_num)
      rw [Real.rpow_one] at hh
      linarith
    have hYtwo : 2 ≤ x * M := by
      have hexp := Real.add_one_le_exp (L ^ (1000 : ℝ))
      linarith
    have hYfloor : Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤
        (⌊x * M⌋₊ : ℝ) := by
      have hh := floor_exp_half_bound (L ^ (1000 : ℝ)) (x * M) hKtwo
        (hx.trans hxY)
      simpa only [div_eq_mul_inv, mul_comm, one_mul] using hh
    have hceil : (Nat.ceil M : ℝ) ≤ z₀ := by
      exact_mod_cast Nat.ceil_le.mpr hzdata.1
    have hDlo : Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (Nat.ceil M : ℝ) := by
      have hMc : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
      linarith [hzdata.2.1, hzdata.2.2.1]
    have hDhi : (Nat.ceil M : ℝ) ≤ Real.exp (2 * L) :=
      hceil.trans hzdata.2.2.2.1
    have hZ' : ∀ z ∈ Z, Nat.ceil M ≤ z ∧ z < Nat.ceil M + Nat.ceil M ∧
        HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z := by
      intro z hz
      have hzD : Nat.ceil M ≤ z := Nat.ceil_le.mpr (hZ z hz).1
      have hMc : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
      have hzupper : (z : ℝ) < 2 * (Nat.ceil M : ℝ) := by
        linarith [(hZ z hz).2.1]
      have hzupperNat : z < Nat.ceil M + Nat.ceil M := by
        have hh : z < 2 * Nat.ceil M := by exact_mod_cast hzupper
        omega
      exact ⟨hzD, hzupperNat, (hZ z hz).2.2.2.2⟩
    have hYlo : x * Real.exp (-η) ≤ x * M := by
      have he : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hfirst : x * Real.exp (-η) ≤ x := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he hxp.le
      exact hfirst.trans hxY
    have hYhi : x * M ≤ x * Real.exp (2 * L) :=
      mul_le_mul_of_nonneg_left (hzdata.1.trans hzdata.2.2.2.1) hxp.le
    exact hrough f g hf hg (Nat.ceil M) h ℓ b (x * M) B₀ x η Z
      hhpos hh hB₀ hηone hx hDlo hDhi hYlo hYhi hZ' hsip
  · have he : Z = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst Z
    simp only [phasedRoughProfile, sum_empty, positivePrefix, sum_const_zero,
      zero_div, norm_zero]
    positivity

#print axioms localPhasedRoughRealBin
end LambertDigits.Foundations.Analytic
