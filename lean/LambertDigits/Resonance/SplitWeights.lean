import LambertDigits.Resonance.SplitRows
import LambertDigits.Resonance.SplitDecode

/-! # The row scales and their geometry -/

noncomputable section
open Finset Real
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice.SplitPoisson

def scale (c : ℕ) (γ h : ℝ) := |γ| * (c : ℝ) ^ h

structure Geometry (P : Grid) (D : Parameters) (c B L : ℕ) (γ : ℝ) : Prop where
  valid : P.Valid
  hc : 1 < (c : ℝ)
  base : B = c ^ P.r
  hγ : γ ≠ 0
  sep : 8 * D.radius ≤ (c : ℝ) ^ P.k
  low : 4 ≤ scale c γ (2 * P.guard)
  high : 4 * D.radius * scale c γ (-P.guard) < 1 - 1 / (B : ℝ) ^ L

variable {P : Grid} {D : Parameters} {c B L : ℕ} {γ : ℝ}

namespace Geometry

variable (h : Geometry P D c B L γ)

include h

theorem pos (u : ℝ) : 0 < scale c γ u :=
  mul_pos (abs_pos.mpr h.hγ) (Real.rpow_pos_of_pos (zero_lt_one.trans h.hc) _)

theorem mono {u v : ℝ} (huv : u ≤ v) : scale c γ u ≤ scale c γ v :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h.hc.le huv) (abs_nonneg _)

theorem lower {u : ℝ} (hu : -(P.r : ℝ) * L + 2 * P.guard ≤ u) :
    1 / (B : ℝ) ^ L ≤ scale c γ u / 4 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (h.mono hu) (by norm_num))
  have hc := zero_lt_one.trans h.hc
  have hp : 0 < ((c : ℝ) ^ P.r) ^ L := by positivity
  rw [h.base, Nat.cast_pow, scale, neg_mul, Real.rpow_add hc, Real.rpow_neg hc.le,
    Real.rpow_natCast_mul hc.le, Real.rpow_natCast]
  have hl := h.low
  unfold scale at hl
  field_simp
  linarith

theorem upper {u : ℝ} (hu : u < -P.guard) :
    4 * D.radius * scale c γ u < 1 - 1 / (B : ℝ) ^ L :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.mono hu.le)
    (mul_nonneg (by norm_num) D.radius_nonneg)) h.high

theorem gap {u v : ℝ} (huv : u + P.k < v) :
    8 * D.radius * scale c γ u ≤ scale c γ v := by
  have hc := zero_lt_one.trans h.hc
  apply le_trans (mul_le_mul_of_nonneg_right h.sep (h.pos u).le)
  apply le_trans _ (h.mono huv.le)
  rw [scale, scale, Real.rpow_add hc]
  exact le_of_eq (by ring)

end Geometry

variable {a : Fin 2 → ℕ} {d : MultiValueData a} {R : ℕ}

theorem pure_read (h : Geometry P D c B L γ)
    (ha : ∀ b, a b = c ^ P.t) (j : ℕ) (w : PaperRestRecord 2 R) (u : Counts) :
    pureValue d 0 (fun n => (n : ℤ)) w.outsideClassCount u / (B : ℝ) ^ j =
    (d.coeff 1 : ℝ) * ((u 0 : ℝ) + w.outsideClassCount 0) *
      (c : ℝ) ^ ((cardSize P.t P.r (outsideSum w) j (total u) : ℤ) : ℝ) := by
  have hc := zero_lt_one.trans h.hc
  rw [pureValue, Fin.prod_univ_two, ha 0, ha 1, h.base]
  unfold cardSize total outsideSum
  push_cast
  rw [Real.rpow_sub hc, show (P.t : ℝ) *
      ((u 0 : ℝ) + u 1 + (w.outsideClassCount 0 + (w.outsideClassCount 1 : ℝ))) =
      P.t * ((u 0 : ℝ) + w.outsideClassCount 0) +
      P.t * ((u 1 : ℝ) + w.outsideClassCount 1) by ring,
    Real.rpow_add hc, Real.rpow_natCast_mul hc.le, Real.rpow_natCast_mul hc.le,
    ← Nat.cast_add, ← Nat.cast_add, mul_comm (j : ℝ),
    Real.rpow_natCast_mul hc.le]
  simp only [Real.rpow_natCast]
  ring

/-- The two colours have the same weight. On a fibre only the first
count can change the observable, by integral multiples of the scale. -/
theorem read_distance (h : Geometry P D c B L (d.coeff 1))
    (ha : ∀ b, a b = c ^ P.t) (j : ℕ) (w : PaperRestRecord 2 R)
    {u v : Counts} {z : ℕ} (hu : visible D u = some z) (hv : visible D v = some z) :
    |pureValue d 0 (fun n => (n : ℤ)) w.outsideClassCount u / (B : ℝ) ^ j -
      pureValue d 0 (fun n => (n : ℤ)) w.outsideClassCount v / (B : ℝ) ^ j| =
    scale c (d.coeff 1) (cardSize P.t P.r (outsideSum w) j z) * |(u 0 : ℝ) - v 0| := by
  rw [pure_read h ha, pure_read h ha, (visible_eq.mp hu).1, (visible_eq.mp hv).1,
    ← sub_mul, ← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans h.hc) _), scale]
  ring

theorem count_width {u v : Counts} {z : ℕ} (hu : visible D u = some z)
    (hv : visible D v = some z) : |(u 0 : ℝ) - v 0| ≤ 2 * D.radius := by
  have h₁ : |(u 0 : ℝ) - z * D.p| ≤ D.radius := (mem_filter.mp (visible_eq.mp hu).2).2
  have h₂ : |(v 0 : ℝ) - z * D.p| ≤ D.radius := (mem_filter.mp (visible_eq.mp hv).2).2
  rw [abs_le] at *
  constructor <;> linarith

theorem count_step {u v : Counts} (hn : u 0 ≠ v 0) : 1 ≤ |(u 0 : ℝ) - v 0| := by
  rcases lt_or_gt_of_ne hn with h | h
  · have ht : (u 0 : ℝ) + 1 ≤ v 0 := by exact_mod_cast h
    linarith [neg_le_abs ((u 0 : ℝ) - v 0)]
  · have ht : (v 0 : ℝ) + 1 ≤ u 0 := by exact_mod_cast h
    linarith [le_abs_self ((u 0 : ℝ) - v 0)]

end LambertDigits.Resonance.Lattice.SplitPoisson
