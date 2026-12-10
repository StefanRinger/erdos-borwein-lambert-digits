import LambertDigits.Resonance.ZeroBlocks.Definitions
import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-! # Normality and the two boundary cylinders

This file uses the `BinaryObstruction.wordAt` and `BinaryObstruction.IsNormal`
definitions.  The half-open digit cylinder is identified with the literal
fractional-part inequality, and prefix frequencies are transferred to
`(N,2N]` without suppressing endpoint terms.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks

noncomputable def prefixFrequency (p : ℕ → Prop) (N : ℕ) : ℝ :=
  ((range N).filter p).card / (N : ℝ)

theorem dyadic_card_eq_prefix_difference (p : ℕ → Prop) (N : ℕ) :
    (((Ioc N (2 * N)).filter p).card : ℝ) =
      (((range (2 * N + 1)).filter p).card : ℝ) - (((range (N + 1)).filter p).card : ℝ) := by
  have hi : Ioc N (2 * N) = Ico (N + 1) (2 * N + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hi]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact sum_Ico_eq_sub _ (by omega)

theorem dyadicFrequency_eq (p : ℕ → Prop) {N : ℕ} (hN : 0 < N) :
    dyadicFrequency p N =
      (2 + 1 / (N : ℝ)) * prefixFrequency p (2 * N + 1) -
        (1 + 1 / (N : ℝ)) * prefixFrequency p (N + 1) := by
  unfold dyadicFrequency prefixFrequency
  rw [dyadic_card_eq_prefix_difference]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem dyadicFrequency_tendsto {p : ℕ → Prop} {a : ℝ}
    (h : Tendsto (prefixFrequency p) atTop (𝓝 a)) :
    Tendsto (dyadicFrequency p) atTop (𝓝 a) := by
  have hn1 : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (f := id) (fun N => by dsimp; omega) tendsto_id
  have hn2 : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (f := id) (fun N => by dsimp; omega) tendsto_id
  have h1 : Tendsto (fun N => prefixFrequency p (N + 1)) atTop (𝓝 a) := h.comp hn1
  have h2 : Tendsto (fun N => prefixFrequency p (2 * N + 1)) atTop (𝓝 a) := h.comp hn2
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim := (((tendsto_const_nhds (x := (2 : ℝ))).add hinv).mul h2).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul h1)
  have hlim' : Tendsto (fun N : ℕ =>
      (2 + 1 / (N : ℝ)) * prefixFrequency p (2 * N + 1) -
        (1 + 1 / (N : ℝ)) * prefixFrequency p (N + 1)) atTop (𝓝 a) := by
    simpa only [add_zero, one_mul, two_mul, add_sub_cancel_right] using hlim
  apply Filter.Tendsto.congr' _ hlim'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (dyadicFrequency_eq p hN).symm

theorem wordAt_zero_iff {B : ℕ} (hB : 0 < B) (L : ℕ) (α : ℝ) (n : ℕ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L α n = 0 ↔
      Int.fract ((B : ℝ) ^ n * α) < 1 / (B : ℝ) ^ L := by
  unfold LambertDigits.Digits.Foundation.BinaryObstruction.wordAt
  rw [Nat.floor_eq_zero, lt_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ L)]
  rw [mul_comm]

theorem normal_dyadic_zero_frequency {B : ℕ} (hB : 0 < B) {α : ℝ}
    (hα : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α) (L : ℕ) :
    Tendsto (dyadicFrequency (fun n =>
      Int.fract ((B : ℝ) ^ n * α) < 1 / (B : ℝ) ^ L)) atTop
      (𝓝 (1 / (B : ℝ) ^ L)) := by
  have h := hα L 0 (pow_pos hB L)
  have hp : (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L α n = 0) =
      (fun n => Int.fract ((B : ℝ) ^ n * α) < 1 / (B : ℝ) ^ L) := by
    funext n
    exact propext (wordAt_zero_iff hB L α n)
  have hprefix : Tendsto (prefixFrequency (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L α n = 0))
      atTop (𝓝 (1 / (B : ℝ) ^ L)) := by
    convert h using 1
    funext N
    unfold prefixFrequency
    congr 3
    ext n
    simp only [mem_filter]
  rw [hp] at hprefix
  exact dyadicFrequency_tendsto hprefix

theorem not_normal_of_dyadic_zero_excess {B L : ℕ} (hB : 0 < B) {α δ : ℝ}
    (hδ : 1 / (B : ℝ) ^ L < δ)
    (hlower : ∀ᶠ N in atTop, δ ≤ dyadicFrequency (fun n =>
      Int.fract ((B : ℝ) ^ n * α) < 1 / (B : ℝ) ^ L) N) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α := by
  intro hα
  have hle := ge_of_tendsto (normal_dyadic_zero_frequency hB hα L) hlower
  linarith

/-- Frequencies of disjoint events add, with the exact dyadic endpoints. -/
theorem dyadicFrequency_or (P Q : ℕ → Prop)
    (hPQ : ∀ n : ℕ, ¬(P n ∧ Q n)) (N : ℕ) :
    dyadicFrequency (fun n => P n ∨ Q n) N =
      dyadicFrequency P N + dyadicFrequency Q N := by
  classical
  unfold dyadicFrequency
  rw [← add_div]
  congr 1
  norm_cast
  simp only [card_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  by_cases hp : P n <;> by_cases hq : Q n
  · exact (hPQ n ⟨hp, hq⟩).elim
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]

/-- Each canonical word has its normal limiting frequency also on `(N,2N]`. -/
theorem normal_dyadic_word_frequency {B : ℕ} {α : ℝ}
    (hα : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α) (L d : ℕ) (hd : d < B ^ L) :
    Tendsto (dyadicFrequency (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L α n = d))
      atTop (𝓝 ((B : ℝ) ^ L)⁻¹) := by
  apply dyadicFrequency_tendsto
  have h := hα L d hd
  simp only [one_div] at h
  convert h using 1
  funext N
  unfold prefixFrequency
  congr 3
  ext n
  simp only [mem_filter]

/-- The two disjoint extreme cylinders have normal frequency exactly `2 B⁻ᴸ`. -/
theorem normal_dyadic_boundary_words {B L : ℕ} (hBL : 2 ≤ B ^ L) {α : ℝ}
    (hα : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α) :
    Tendsto (dyadicFrequency (fun n =>
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L α n = 0 ∨
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L α n = B ^ L - 1))
      atTop (𝓝 (2 * ((B : ℝ) ^ L)⁻¹)) := by
  have h0 := normal_dyadic_word_frequency hα L 0 (by omega)
  have h1 := normal_dyadic_word_frequency hα L (B ^ L - 1) (by omega)
  have h := h0.add h1
  convert h using 1
  · funext N
    apply dyadicFrequency_or
    intro n hn
    omega
  · ring

/-- Strict proximity to an integer is contained in the two extreme cylinders.
The use of a containing half-open cylinder also handles its boundary exactly. -/
theorem zeroEvent_boundary_words {B L : ℕ} (hB : 0 < B) (hBL : 1 ≤ B ^ L)
    (α : ℝ) (n : ℕ) (hn : zeroEvent B α L n) :
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L α n = 0 ∨
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L α n = B ^ L - 1 := by
  have hpow : (0 : ℝ) < (B : ℝ) ^ L := pow_pos (by exact_mod_cast hB) L
  rcases min_lt_iff.mp hn with hleft | hright
  · left
    apply (wordAt_zero_iff hB L α n).2
    simpa only [one_div] using hleft
  · right
    unfold LambertDigits.Digits.Foundation.BinaryObstruction.wordAt
    apply (Nat.floor_eq_iff (mul_nonneg hpow.le (Int.fract_nonneg _))).2
    have hcast : ((B ^ L - 1 : ℕ) : ℝ) = (B : ℝ) ^ L - 1 := by
      rw [Nat.cast_sub hBL, Nat.cast_pow, Nat.cast_one]
    rw [hcast]
    constructor
    · have hm := (mul_lt_mul_iff_left₀ hpow).2 hright
      rw [inv_mul_cancel₀ hpow.ne'] at hm
      nlinarith
    · have hm := mul_lt_mul_of_pos_left (Int.fract_lt_one ((B : ℝ) ^ n * α)) hpow
      nlinarith

/-- A normal real number has lower two-sided frequency at most `2 B⁻ᴸ`.
No nonnegativity of the real number or its coefficients is needed. -/
theorem normal_lowerFrequency_zeroEvent_le {B L : ℕ}
    (hB : 2 ≤ B) (hL : 1 ≤ L) {α : ℝ}
    (hα : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α) :
    lowerFrequency (zeroEvent B α L) ≤ 2 * ((B : ℝ) ^ L)⁻¹ := by
  have hBL : 2 ≤ B ^ L := le_trans hB (Nat.le_pow (by omega))
  have hlim := normal_dyadic_boundary_words hBL hα
  calc
    _ ≤ lowerFrequency (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L α n = 0 ∨
        LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L α n = B ^ L - 1) :=
      lowerFrequency_mono (zeroEvent_boundary_words (by omega) (by omega) α)
    _ = _ := hlim.liminf_eq

end LambertDigits.Resonance.ZeroBlocks
