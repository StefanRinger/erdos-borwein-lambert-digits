import LambertDigits.Pisot.Effective.GridComplex
import Mathlib.Algebra.Order.Floor.Ring

/-! # Approximation on a finite square and rounding to a coarser grid -/

noncomputable section
namespace LambertDigits.Pisot.Rates.Effective.Grid

private theorem point_re (m : ℕ) (z : Point) : (point m z).re = (z.1 : ℝ) / m := by
  rw [point, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  simp [value]

private theorem point_im (m : ℕ) (z : Point) : (point m z).im = (z.2 : ℝ) / m := by
  rw [point, ← Complex.ofReal_natCast, Complex.div_ofReal_im]
  simp [value]

private theorem in_coordinates {s : ℕ} {a : ℤ} (hl : -(s : ℤ) ≤ a) (hu : a ≤ s) :
    a ∈ coordinates s := by
  apply List.mem_map.mpr
  exact ⟨(a + s).toNat, List.mem_range.mpr (by omega), by omega⟩

private theorem axis {r m : ℕ} (hm : 0 < m) {x : ℝ} (hx : |x| ≤ (r : ℝ)) :
    ∃ a ∈ coordinates ((r + 1) * m), |(a : ℝ) / m - x| ≤ 1 / (m : ℝ) := by
  let a := ⌊x * m⌋
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h₁ : (a : ℝ) ≤ x * m := Int.floor_le _
  have h₂ : x * m < a + 1 := Int.lt_floor_add_one _
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  refine ⟨a, in_coordinates ?_ ?_, ?_⟩
  · apply Int.le_floor.mpr
    push_cast
    linarith [mul_le_mul_of_nonneg_right hl hp.le]
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith [mul_le_mul_of_nonneg_right hu hp.le]
  · rw [abs_le]
    constructor <;> field_simp <;> linarith

/-- The enumerated square includes a point within two mesh units of each root. -/
theorem exists_point {r m : ℕ} (hm : 0 < m) (w : ℂ) (hw : ‖w‖ ≤ (r : ℝ)) :
    ∃ z ∈ square ((r+1)*m), ‖point m z - w‖ ≤ 2 / (m : ℝ) := by
  obtain ⟨a, ha, ha'⟩ := axis hm ((Complex.abs_re_le_norm w).trans hw)
  obtain ⟨b, hb, hb'⟩ := axis hm ((Complex.abs_im_le_norm w).trans hw)
  refine ⟨(a,b), List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩, ?_⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, point_re, point_im]
  exact (add_le_add ha' hb').trans (by apply le_of_eq; ring)

/-- The two natural quotients in the signed decoder each leave a remainder
between zero and the divisor. Their difference costs at most one grid unit. -/
private theorem truncate_error {d : ℕ} (hd : 0 < d) (a : ℤ) :
    |(a : ℝ) - d * (truncate d a : ℝ)| ≤ d := by
  have hrem (n : ℕ) : ((n % d : ℕ) : ℝ) + d * ((n / d : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mod_add_div n d
  have hbound (n : ℕ) : ((n % d : ℕ) : ℝ) ≤ d := by
    exact_mod_cast (Nat.mod_lt n hd).le
  have he : (a : ℝ) = a.toNat - ((-a).toNat : ℝ) := by
    exact_mod_cast (show a = (a.toNat : ℤ) - (-a).toNat by omega)
  rw [abs_le, truncate, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  constructor <;> linarith only [he, hrem a.toNat, hrem (-a).toNat, hbound a.toNat,
    hbound (-a).toNat, Nat.cast_nonneg (α := ℝ) (a.toNat % d),
    Nat.cast_nonneg (α := ℝ) ((-a).toNat % d)]

private theorem round_axis {b d : ℕ} (hb : 0 < b) (hd : 0 < d) (a : ℤ) :
    |(a : ℝ) / ((b*d : ℕ) : ℝ) - (truncate d a : ℝ) / b| ≤ 1 / (b : ℝ) := by
  rw [Nat.cast_mul, abs_le]
  obtain ⟨hl,hu⟩ := abs_le.mp (truncate_error hd a)
  constructor <;> field_simp <;> linarith

theorem rounded {b d : ℕ} (hb : 0 < b) (hd : 0 < d) (z : Point) :
    ‖point (b*d) z - point b (truncate d z.1, truncate d z.2)‖ ≤ 2 / (b : ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, point_re, point_re, point_im, point_im]
  exact (add_le_add (round_axis hb hd z.1) (round_axis hb hd z.2)).trans (by apply le_of_eq; ring)

end LambertDigits.Pisot.Rates.Effective.Grid
