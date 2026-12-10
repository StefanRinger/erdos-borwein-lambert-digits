import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-!
# A dyadic zero-block excess contradicts the actual normality definition

This file uses the `BinaryObstruction.wordAt` and `BinaryObstruction.IsNormal`
definitions.  The half-open digit cylinder is identified with the literal
fractional-part inequality, and prefix frequencies are transferred to
`(N,2N]` without suppressing endpoint terms.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def prefixFrequency (p : ℕ → Prop) (N : ℕ) : ℝ :=
  ((range N).filter p).card / (N : ℝ)

noncomputable def dyadicFrequency (p : ℕ → Prop) (N : ℕ) : ℝ :=
  ((Ioc N (2 * N)).filter p).card / (N : ℝ)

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

end LambertDigits.Digits.Foundation.Resonant
