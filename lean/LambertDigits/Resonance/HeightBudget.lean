import LambertDigits.Resonance.HeightWeights

/-! # A uniform interval bound for every selected height -/

noncomputable section
open Finset
namespace LambertDigits.Resonance.Lattice.Grid
variable (P : Grid)

def tail (q : ℝ) (J : ℕ) : ℝ :=
  q ^ (-P.k) / (1 - q ^ (-P.k)) + J * q ^ (-(P.H : ℝ))

def span (q R : ℝ) : ℝ := 1 + 3 * R * q ^ (-P.k)

def places (q Γ slope : ℝ) : ℝ :=
  1 + (P.span q (envelope P Γ slope) + 1) / (slope / Γ)

/-- Uniform bounds, independent of the record, the row and the precise height. -/
structure Budget (q B J L : ℕ) (γ Γ slope θ : ℝ) : Prop where
  hq : 1 < (q : ℝ)
  hB : 2 ≤ (B : ℝ)
  hL : 0 < L
  base : B = q ^ P.r
  hγ : 1 ≤ |γ|
  hΓ : 1 ≤ Γ
  hs : 0 < slope
  hθ : 0 < θ
  hg : 0 ≤ P.guard
  ht : q ^ (-P.k : ℝ) ≤ (1 : ℝ) / 4
  hj : (J : ℝ) * (q : ℝ) ^ (-(P.H : ℝ)) ≤ (q : ℝ) ^ (-P.k)
  guard : (q : ℝ) ^ (-P.guard) * envelope P Γ slope * |γ| < 1 / 4
  cost : Real.exp 7 * P.places q Γ slope / P.threshold ≤ θ

namespace Budget
variable {P} {q B J L : ℕ} {γ Γ slope θ : ℝ} (h : P.Budget q B J L γ Γ slope θ)
include h

theorem cap : 0 ≤ envelope P Γ slope :=
  add_nonneg (mul_nonneg (mul_nonneg (by linarith [h.hΓ]) h.hs.le) (by positivity)) zero_le_one

theorem tail_le : P.tail q J ≤ 3 * (q : ℝ) ^ (-P.k) := by
  have hx := h.ht
  have hp := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) q) (-P.k)
  have hge : 0 < 1 - (q : ℝ) ^ (-P.k) := by linarith
  have hd : (q : ℝ) ^ (-P.k) / (1 - (q : ℝ) ^ (-P.k)) ≤ 2 * (q : ℝ) ^ (-P.k) := by
    rw [div_le_iff₀ hge]
    nlinarith only [hp, mul_le_mul_of_nonneg_right hx hp]
  unfold tail
  linarith [h.hj]

theorem span_nonneg : 0 ≤ P.span q (envelope P Γ slope) := by
  have := h.cap
  unfold span
  positivity

theorem places_nonneg : 0 ≤ P.places q Γ slope := by
  have := h.span_nonneg
  have := h.hs
  have : 0 < Γ := by linarith [h.hΓ]
  unfold places
  positivity

theorem short {z : ℝ} (hz : z ≤ -P.guard) :
    (q : ℝ) ^ z * envelope P Γ slope + envelope P Γ slope * (q : ℝ) ^ z * P.tail q J <
      1 / |γ| - (1 / (B : ℝ) ^ L) / |γ| := by
  have hp : 0 < |γ| := by linarith [h.hγ]
  have hb : 2 ≤ (B : ℝ) ^ L := h.hB.trans (le_self_pow₀ (by linarith [h.hB]) h.hL.ne')
  have hd : 1 / (B : ℝ) ^ L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb
  have ht : P.tail q J ≤ 1 := by linarith [h.tail_le, h.ht]
  have hs : (q : ℝ) ^ z * envelope P Γ slope * |γ| < 1 / 4 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h.hq.le hz) h.cap) hp.le) h.guard
  have hc := mul_le_mul_of_nonneg_left ht (mul_nonneg h.cap
    (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) q) z))
  rw [← sub_div, lt_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right hc hp.le]

theorem width_le {z : ℝ} (hz : -(P.r : ℝ) * L + 2 * P.guard ≤ z) :
    (1 / (B : ℝ) ^ L) / |γ| + envelope P Γ slope * (q : ℝ) ^ z * P.tail q J ≤
      (q : ℝ) ^ z * P.span q (envelope P Γ slope) := by
  have hp : 0 < |γ| := by linarith [h.hγ]
  have hsc : 0 ≤ (q : ℝ) ^ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha : (1 / (B : ℝ) ^ L) / |γ| ≤ (q : ℝ) ^ z := by
    apply (div_le_self (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ) ^ L) h.hγ).trans
    rw [h.base, Nat.cast_pow, ← pow_mul, one_div, ← Real.rpow_natCast,
      ← Real.rpow_neg (Nat.cast_nonneg _), Nat.cast_mul]
    exact Real.rpow_le_rpow_of_exponent_le h.hq.le (by linarith [h.hg])
  unfold span
  linarith [mul_le_mul_of_nonneg_left h.tail_le (mul_nonneg h.cap hsc)]

end Budget
end LambertDigits.Resonance.Lattice.Grid
