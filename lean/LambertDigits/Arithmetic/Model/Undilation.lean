import LambertDigits.Arithmetic.Model.Foundations
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

/-! # One sided removal of the dilation average

Paper: `lem:inc-descaling`.
Nearby dilations are selected before averaging. All errors have
explicit constants; the threshold depends on η only after η is chosen.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Arithmetic.Model

def prefixSum (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑ m ∈ Ioc 0 ⌊x⌋₊, a m

def intervalSum (a : ℕ → ℝ) (u v : ℝ) : ℝ :=
  ∑ m ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a m

def dyadicMean (a : ℕ → ℝ) (Y : ℝ) : ℝ := intervalSum a Y (2 * Y) / Y

theorem prefixSum_add_intervalSum (a : ℕ → ℝ) {u v : ℝ} (huv : u ≤ v) :
    prefixSum a u + intervalSum a u v = prefixSum a v := by
  exact sum_Ioc_consecutive a (Nat.zero_le _) (Nat.floor_mono huv)

theorem intervalSum_eq_sub (a : ℕ → ℝ) {u v : ℝ} (huv : u ≤ v) :
    intervalSum a u v = prefixSum a v - prefixSum a u := by
  have h := prefixSum_add_intervalSum a huv
  linarith

theorem abs_intervalSum_le (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |intervalSum a u v| ≤ v - u + 1 := by
  have hv : 0 ≤ v := hu.trans huv
  have hfloor : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv
  have hcount : ((Ioc ⌊u⌋₊ ⌊v⌋₊).card : ℝ) ≤ v - u + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub hfloor]
    have hfu := Nat.lt_floor_add_one u
    have hfv := Nat.floor_le hv
    linarith
  calc
    |intervalSum a u v| ≤ ∑ m ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, |a m| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, (1 : ℝ) := sum_le_sum (fun m _ => ha m)
    _ = ((Ioc ⌊u⌋₊ ⌊v⌋₊).card : ℝ) := by simp
    _ ≤ v - u + 1 := hcount

theorem abs_dyadicSum_sub_le (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1)
    {Y u : ℝ} (hY : 0 ≤ Y) (hYu : Y ≤ u) :
    |intervalSum a u (2 * u) - intervalSum a Y (2 * Y)| ≤ 3 * (u - Y) + 2 := by
  have hu : 0 ≤ u := hY.trans hYu
  have hid : intervalSum a u (2 * u) - intervalSum a Y (2 * Y) =
      intervalSum a (2 * Y) (2 * u) - intervalSum a Y u := by
    rw [intervalSum_eq_sub a (by linarith : u ≤ 2 * u),
      intervalSum_eq_sub a (by linarith : Y ≤ 2 * Y),
      intervalSum_eq_sub a (by linarith : 2 * Y ≤ 2 * u),
      intervalSum_eq_sub a hYu]
    ring
  rw [hid]
  have h1 := abs_intervalSum_le a ha (by linarith : 0 ≤ 2 * Y)
    (by linarith : 2 * Y ≤ 2 * u)
  have h2 := abs_intervalSum_le a ha hY hYu
  have ht := abs_sub (intervalSum a (2 * Y) (2 * u)) (intervalSum a Y u)
  linarith

/-- Endpoint comparison. The explicit `3/Y` absorbs every floor error. -/
theorem abs_dyadicMean_sub_le (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1)
    {Y u : ℝ} (hY : 0 < Y) (hYu : Y ≤ u) :
    |dyadicMean a u - dyadicMean a Y| ≤ 4 * ((u - Y) / u) + 3 / Y := by
  have hu : 0 < u := hY.trans_le hYu
  have hdiff := abs_dyadicSum_sub_le a ha hY.le hYu
  have hsum := abs_intervalSum_le a ha hY.le (by linarith : Y ≤ 2 * Y)
  have hid : dyadicMean a u - dyadicMean a Y =
      (intervalSum a u (2 * u) - intervalSum a Y (2 * Y)) / u +
        intervalSum a Y (2 * Y) * (Y - u) / (u * Y) := by
    unfold dyadicMean
    field_simp
    <;> ring
  rw [hid]
  have hb : |intervalSum a Y (2 * Y) * (Y - u) / (u * Y)| ≤
      (Y + 1) * (u - Y) / (u * Y) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hu hY), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hYu)]
    apply div_le_div_of_nonneg_right _ (mul_pos hu hY).le
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hYu)
  have hd : |(intervalSum a u (2 * u) - intervalSum a Y (2 * Y)) / u| ≤
      (3 * (u - Y) + 2) / u := by
    rw [abs_div, abs_of_pos hu]
    exact div_le_div_of_nonneg_right hdiff hu.le
  have htotal := abs_add_le
    ((intervalSum a u (2 * u) - intervalSum a Y (2 * Y)) / u)
    (intervalSum a Y (2 * Y) * (Y - u) / (u * Y))
  have herr : (3 * (u - Y) + 2) / u + (Y + 1) * (u - Y) / (u * Y) ≤
      4 * ((u - Y) / u) + 3 / Y := by
    apply (le_of_sub_nonneg ?_)
    field_simp
    nlinarith
  linarith

def nearDilations (D : ℕ) (eta : ℝ) : Finset ℕ :=
  (Icc 1 D).filter fun d => (1 - eta) * D < (d : ℝ)

def nearMean (a : ℕ → ℝ) (D : ℕ) (eta Y : ℝ) : ℝ :=
  (∑ d ∈ nearDilations D eta, dyadicMean a ((D : ℝ) * Y / d)) /
    (nearDilations D eta).card

theorem near_dilations_nonempty {D : ℕ} (hD : 0 < D) {eta : ℝ}
    (heta : 0 < eta) : (nearDilations D eta).Nonempty := by
  refine ⟨D, ?_⟩
  simp only [nearDilations, mem_filter, mem_Icc]
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  exact ⟨⟨hD, le_rfl⟩, by nlinarith⟩

/-- Every already restricted dilation is uniformly close to the original scale. -/
theorem near_dilation_comparison (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1)
    {D d : ℕ} {eta Y : ℝ} (hd : d ∈ nearDilations D eta) (hY : 0 < Y) :
    |dyadicMean a ((D : ℝ) * Y / d) - dyadicMean a Y| ≤ 4 * eta + 3 / Y := by
  obtain ⟨hdI, hnear⟩ := mem_filter.mp hd
  obtain ⟨hdpos, hdD⟩ := mem_Icc.mp hdI
  have hdpos' : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (hdpos.trans hdD)
  have hdD' : (d : ℝ) ≤ D := by exact_mod_cast hdD
  have hu : Y ≤ (D : ℝ) * Y / d := by
    apply (le_div_iff₀ hdpos').mpr
    nlinarith
  have hratio : (((D : ℝ) * Y / d - Y) / ((D : ℝ) * Y / d)) ≤ eta := by
    apply (div_le_iff₀ (div_pos (mul_pos hDpos hY) hdpos')).mpr
    apply (le_of_sub_nonneg ?_)
    field_simp
    nlinarith
  have hc := abs_dyadicMean_sub_le a ha hY hu
  linarith

theorem near_mean_le (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1)
    {D : ℕ} (hD : 0 < D) {eta Y : ℝ} (heta : 0 < eta) (hY : 0 < Y) :
    nearMean a D eta Y ≤ dyadicMean a Y + 4 * eta + 3 / Y := by
  have hc : (0 : ℝ) < (nearDilations D eta).card := by
    exact_mod_cast card_pos.mpr (near_dilations_nonempty hD heta)
  unfold nearMean
  apply (div_le_iff₀ hc).mpr
  have hb : ∀ d ∈ nearDilations D eta,
      dyadicMean a ((D : ℝ) * Y / d) ≤ dyadicMean a Y + 4 * eta + 3 / Y := by
    intro d hd
    have h := near_dilation_comparison a ha hd hY
    have hab := le_abs_self (dyadicMean a ((D : ℝ) * Y / d) - dyadicMean a Y)
    linarith
  calc
    _ ≤ ∑ _d ∈ nearDilations D eta, (dyadicMean a Y + 4 * eta + 3 / Y) :=
      sum_le_sum hb
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Lemma, the one sided half. First η is fixed, then the scale
threshold is chosen. This half needs no D→∞; D≥1 suffices.
-/
theorem undilation_one_sided (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1)
    (D : ℝ → ℕ) (hD : ∀ Y, 1 ≤ Y → 0 < D Y) (b : ℝ)
    (hmittel : ∀ eta : ℝ, 0 < eta → eta < 1 / 4 →
      ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
        ∀ Y : ℝ, Y0 ≤ Y → b - ε ≤ nearMean a (D Y) eta Y) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → b - ε ≤ dyadicMean a Y := by
  intro ε hε
  let eta : ℝ := min (ε / 32) (1 / 8)
  have heta : 0 < eta := lt_min (by positivity) (by norm_num)
  have heta_small : eta < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have heta_eps : 4 * eta ≤ ε / 8 := by
    have h := min_le_left (ε / 32) (1 / 8)
    dsimp [eta]
    linarith
  obtain ⟨Y1, hY1, hm⟩ := hmittel eta heta heta_small (ε / 4) (by positivity)
  refine ⟨max Y1 (12 / ε), le_trans hY1 (le_max_left _ _), ?_⟩
  intro Y hY
  have hY1Y : Y1 ≤ Y := (le_max_left _ _).trans hY
  have hYone : 1 ≤ Y := hY1.trans hY1Y
  have hYpos : 0 < Y := by linarith
  have hlarge : 12 / ε ≤ Y := (le_max_right _ _).trans hY
  have htail : 3 / Y ≤ ε / 4 := by
    have hprod := (div_le_iff₀ hε).mp hlarge
    apply (div_le_iff₀ hYpos).mpr
    nlinarith
  have hl := hm Y hY1Y
  have hu := near_mean_le a ha (hD Y hYone) heta hYpos
  linarith

def emptyIndicator (m : ℕ) : ℝ := if Hplus m = 0 then 1 else 0

theorem empty_indicator_abs_le (m : ℕ) : |emptyIndicator m| ≤ 1 := by
  unfold emptyIndicator
  split_ifs <;> norm_num

theorem dyadic_mean_empty_indicator (Y : ℝ) :
    dyadicMean emptyIndicator Y = (Vdyadic Y : ℝ) / Y := by
  classical
  simp [dyadicMean, intervalSum, emptyIndicator, Vdyadic, dyadicCount,
    Finset.sum_boole]
  congr 1
  norm_cast
  congr 1
  ext m
  simp

#print axioms undilation_one_sided

end LambertDigits.Arithmetic.Model
