/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIProgression
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIRoughArithmetic
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIRoughFourier
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.RightWindows

/-! # The finite weighted rough-sum step from the short-interval estimate -/

namespace LambertDigits.Correlation.Construction

open Finset MeasureTheory
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

theorem si_weighted_rough_from_windows (f g : ℕ → ℂ)
    (hf : OneBounded f) (hg : OneBounded g) (Z : Finset ℕ) (c : ℕ → ℂ)
    (D h N : ℕ) (hD : 0 < D) (hN : 0 < N)
    (L U V B : ℝ) (hL : 1 ≤ L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hh : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (hZ : ∀ z ∈ Z, D ≤ z ∧ z < D + D) (hc : ∀ z ∈ Z, ‖c z‖ ≤ 1)
    (hratio : (D : ℝ) / N ≤ L ^ (-21 / 20 : ℝ))
    (hFourier : ∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ U * L ^ (-49 / 50 : ℝ))
    (hFourth : (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V / D * L ^ (-98 / 25 : ℝ))
    (hshort :
      (∀ α : ℝ, (∑ v ∈ range N, ‖shortWindowSum f D α (v + 1)‖) ≤
        B * N * D * L ^ (-4 / 5 : ℝ)) ∨
      (∀ α : ℝ, (∑ v ∈ range N, ‖shortWindowSum g D α (v + 1)‖) ≤
        B * N * D * L ^ (-4 / 5 : ℝ))) :
    ‖weightedRoughShiftAverage f g Z c h N‖ ≤
      3 * (1 + U * V) * (1 + B) * (2 * (h : ℝ) + 1) * L ^ (-21 / 20 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let r : ℝ := 2 * (h : ℝ) + 1
  have hr : 1 ≤ r := by
    dsimp only [r]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hrL : r ≤ 3 * L ^ (1 / 100 : ℝ) := by
    have hone := Real.one_le_rpow hL (show (0 : ℝ) ≤ 1 / 100 by norm_num)
    dsimp only [r]
    linarith
  have hZu : ∀ z ∈ Z, z ≤ 2 * D := by
    intro z hz
    have hz' := (hZ z hz).2
    omega
  have hmass := rough_coefficient_mass_le_one Z c D hD hZ hc
  have hboundary : 2 * (D : ℝ) / N * (∑ z ∈ Z, ‖c z / (z : ℂ)‖) ≤
      2 * ((D : ℝ) / N) := by
    have hh := mul_le_mul_of_nonneg_left hmass
      (show 0 ≤ 2 * (D : ℝ) / N by positivity)
    simpa only [mul_one, mul_div_assoc] using hh
  have hlow := rough_low_term_bound D h N hD hN
    (L ^ (-21 / 20 : ℝ)) (Real.rpow_nonneg hLp.le _)
  have hraw : ‖weightedRoughShiftAverage f g Z c h N‖ ≤
      2 * ((D : ℝ) / N) + r * L ^ (-21 / 20 : ℝ) +
      r * U * V * B * L ^ (-3 / 2 : ℝ) +
      U * V * r ^ 2 * ((D : ℝ) / N) * L ^ (-7 / 10 : ℝ) := by
    rcases hshort with hleft | hright
    · have hb := weighted_rough_shift_average_bound f g hf hg Z c D h N hD hN hZu
        (L ^ (-21 / 20 : ℝ)) (U * L ^ (-49 / 50 : ℝ))
        (V / D * L ^ (-98 / 25 : ℝ)) (B * N * D * L ^ (-4 / 5 : ℝ))
        (Real.rpow_pos_of_pos hLp _) (by positivity) (by positivity)
        hFourier hFourth (si_forward_windows f D N _ hleft)
      rw [add_div] at hb
      have hhigh := si_rough_high_left_identity D N hD hN r L U V B hLp
      dsimp only [r] at hhigh
      rw [hhigh] at hb
      have hbase : ‖weightedRoughShiftAverage f g Z c h N‖ ≤
          2 * ((D : ℝ) / N) + r * L ^ (-21 / 20 : ℝ) +
            r * U * V * B * L ^ (-3 / 2 : ℝ) := by
        dsimp only [r]
        nlinarith only [hb, hlow, hboundary]
      exact hbase.trans (le_add_of_nonneg_right (by positivity))
    · have hb := completion_rough_shift_average_bound_right_short f g hf hg Z c D h N
        hD hN hZu (L ^ (-21 / 20 : ℝ)) (U * L ^ (-49 / 50 : ℝ))
        (V / D * L ^ (-98 / 25 : ℝ)) (B * N * D * L ^ (-4 / 5 : ℝ))
        (Real.rpow_pos_of_pos hLp _) (by positivity) (by positivity)
        hFourier hFourth hright
      dsimp only at hb
      rw [add_div] at hb
      have hhigh := si_rough_high_right_identity D N hD hN r L U V B hLp
      dsimp only [r] at hhigh
      rw [hhigh] at hb
      dsimp only [r]
      nlinarith only [hb, hlow, hboundary]
  exact si_rough_numerical_budget hL hU hV hB hr hrL hratio hraw

/-- Real cutoff for the starting point. The natural-number Fourier prefix
is floor Y, while the window hypothesis remains at the admissible real Y.
The factor two is introduced before the natural-number rough-sum theorem. -/
theorem si_weighted_rough_real_origin (f g : ℕ → ℂ)
    (hf : OneBounded f) (hg : OneBounded g) (Z : Finset ℕ) (c : ℕ → ℂ)
    (D h : ℕ) (hD : 0 < D) (Y L U V B₀ : ℝ)
    (hY : 2 ≤ Y) (hL : 1 ≤ L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hB₀ : 0 ≤ B₀)
    (hh : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (hZ : ∀ z ∈ Z, D ≤ z ∧ z < D + D) (hc : ∀ z ∈ Z, ‖c z‖ ≤ 1)
    (hratio : (D : ℝ) / ⌊Y⌋₊ ≤ L ^ (-21 / 20 : ℝ))
    (hFourier : ∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ U * L ^ (-49 / 50 : ℝ))
    (hFourth : (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V / D * L ^ (-98 / 25 : ℝ))
    (hshort :
      (∀ α : ℝ, (∑ v ∈ range ⌊Y⌋₊, ‖shortWindowSum f D α (v + 1)‖) ≤
        B₀ * Y * D * L ^ (-4 / 5 : ℝ)) ∨
      (∀ α : ℝ, (∑ v ∈ range ⌊Y⌋₊, ‖shortWindowSum g D α (v + 1)‖) ≤
        B₀ * Y * D * L ^ (-4 / 5 : ℝ))) :
    ‖positivePrefix (weightedRoughShiftProfile f g Z c h) ⌊Y⌋₊ / (Y : ℂ)‖ ≤
      6 * (1 + U * V) * (1 + B₀) * (2 * (h : ℝ) + 1) * L ^ (-21 / 20 : ℝ) := by
  have hYp : 0 < Y := by linarith
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hfloor : Y / 2 ≤ (⌊Y⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one Y
    linarith
  have hN : 0 < ⌊Y⌋₊ := by
    have hh : (0 : ℝ) < ⌊Y⌋₊ := (by positivity : 0 < Y / 2).trans_le hfloor
    exact_mod_cast hh
  have hK : B₀ * Y * D * L ^ (-4 / 5 : ℝ) ≤
      (2 * B₀) * (⌊Y⌋₊ : ℝ) * D * L ^ (-4 / 5 : ℝ) := by
    have hy : Y ≤ 2 * (⌊Y⌋₊ : ℝ) := by linarith
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hB₀)
        (Nat.cast_nonneg D)) (Real.rpow_nonneg hLp.le (-4 / 5 : ℝ))
    convert hh using 1 <;> ring
  have hshort' :
      (∀ α : ℝ, (∑ v ∈ range ⌊Y⌋₊, ‖shortWindowSum f D α (v + 1)‖) ≤
        (2 * B₀) * (⌊Y⌋₊ : ℝ) * D * L ^ (-4 / 5 : ℝ)) ∨
      (∀ α : ℝ, (∑ v ∈ range ⌊Y⌋₊, ‖shortWindowSum g D α (v + 1)‖) ≤
        (2 * B₀) * (⌊Y⌋₊ : ℝ) * D * L ^ (-4 / 5 : ℝ)) := by
    rcases hshort with hf | hg
    · exact Or.inl (fun α => (hf α).trans hK)
    · exact Or.inr (fun α => (hg α).trans hK)
  have hb := si_weighted_rough_from_windows f g hf hg Z c D h ⌊Y⌋₊ hD hN
    L U V (2 * B₀) hL hU hV (by positivity) hh hZ hc hratio hFourier hFourth hshort'
  have he : positivePrefix (weightedRoughShiftProfile f g Z c h) ⌊Y⌋₊ / (Y : ℂ) =
      ((⌊Y⌋₊ : ℂ) / (Y : ℂ)) * weightedRoughShiftAverage f g Z c h ⌊Y⌋₊ := by
    have hNC : (⌊Y⌋₊ : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hYp.ne'
    unfold weightedRoughShiftAverage
    field_simp [hNC, hYC]
  have hnorm : ‖(⌊Y⌋₊ : ℂ) / (Y : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hYp.le]
    exact (div_le_one hYp).mpr (Nat.floor_le hYp.le)
  have hreal : ‖positivePrefix (weightedRoughShiftProfile f g Z c h) ⌊Y⌋₊ / (Y : ℂ)‖ ≤
      3 * (1 + U * V) * (1 + 2 * B₀) * (2 * (h : ℝ) + 1) * L ^ (-21 / 20 : ℝ) := by
    rw [he, norm_mul]
    simpa only [one_mul] using mul_le_mul hnorm hb (norm_nonneg _) zero_le_one
  have hcoef : 3 * (1 + U * V) * (1 + 2 * B₀) ≤
      6 * (1 + U * V) * (1 + B₀) := by
    nlinarith [mul_nonneg hU hV]
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (by positivity)) (Real.rpow_nonneg hLp.le _))

/-- Comparison with the exact short-interval statement. Only D and Y
appear in the range hypotheses, regardless of which factor is good. -/
theorem si_weighted_rough_from_si (f g : ℕ → ℂ)
    (hf : OneBounded f) (hg : OneBounded g) (Z : Finset ℕ) (c : ℕ → ℂ)
    (D h : ℕ) (hD : 0 < D) (Y L U V B₀ x η : ℝ)
    (hY : 2 ≤ Y) (hL : 1 ≤ L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hB₀ : 0 ≤ B₀)
    (hh : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (hZ : ∀ z ∈ Z, D ≤ z ∧ z < D + D) (hc : ∀ z ∈ Z, ‖c z‖ ≤ 1)
    (hratio : (D : ℝ) / ⌊Y⌋₊ ≤ L ^ (-21 / 20 : ℝ))
    (hFourier : ∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ U * L ^ (-49 / 50 : ℝ))
    (hFourth : (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V / D * L ^ (-98 / 25 : ℝ))
    (hsi : ShortIntervalCondition B₀ L x η f ∨ ShortIntervalCondition B₀ L x η g)
    (hDlo : Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ))
    (hDhi : (D : ℝ) ≤ Real.exp (2 * L))
    (hYlo : x * Real.exp (-η) ≤ Y) (hYhi : Y ≤ x * Real.exp (2 * L)) :
    ‖positivePrefix (weightedRoughShiftProfile f g Z c h) ⌊Y⌋₊ / (Y : ℂ)‖ ≤
      6 * (1 + U * V) * (1 + B₀) * (2 * (h : ℝ) + 1) * L ^ (-21 / 20 : ℝ) := by
  apply si_weighted_rough_real_origin f g hf hg Z c D h hD Y L U V B₀
    hY hL hU hV hB₀ hh hZ hc hratio hFourier hFourth
  rcases hsi with hleft | hright
  · exact Or.inl (fun α => hleft D hDlo hDhi Y hYlo hYhi α)
  · exact Or.inr (fun α => hright D hDlo hDhi Y hYlo hYhi α)

end LambertDigits.Correlation.Construction
