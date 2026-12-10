import LambertDigits.Divisors.GeometricShift
import LambertDigits.Divisors.TraceKernel
import LambertDigits.Thin.ProgressionMean

/-! # The uniform central circle gap in coefficient isolation

The observation shift is independent of the sampled unit. Its central
circle distance is bounded below using only the nonvanishing integer
multiplier in  `thm:pisot-large-divisors`.
-/

noncomputable section

namespace LambertDigits.Divisors

/-- The common geometric shift gives every nonzero bounded integer phase
a fixed positive central circle gap, uniformly over the finite unit sample. -/
theorem unit_center_circle_gap
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) {q : ℕ} (hq : 0 < q)
    {J : ℝ} (hJ : 1 ≤ J) {a k : ℤ} (ha : a ≠ 0) (hk : k ≠ 0)
    (hkJ : |(k : ℝ)| ≤ J) :
    let j := geometricShift β ((q : ℝ) * J * |(a : ℝ)|)
    1 ≤ j ∧
      1 / (4 * β * J) <
        ‖((q : ℝ) * traceKernel hβ (j : ℤ) * ((k * a : ℤ) : ℝ) : UnitAddCircle)‖ ∧
      ‖((q : ℝ) * traceKernel hβ (j : ℤ) * ((k * a : ℤ) : ℝ) : UnitAddCircle)‖ ≤ 1 / 4 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ.1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have ha1 := LambertDigits.Thin.one_le_abs_int_coefficient ha
  have hk1 := LambertDigits.Thin.one_le_abs_int_coefficient hk
  let A : ℝ := (q : ℝ) * J * |(a : ℝ)|
  have hA : 1 ≤ A := by
    have hqJ : 1 ≤ (q : ℝ) * J := by nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hJ)]
    dsimp [A]
    nlinarith [mul_nonneg (sub_nonneg.mpr hqJ) (sub_nonneg.mpr ha1)]
  let j := geometricShift β A
  obtain ⟨hj, hlo, hhi, hjlog⟩ := geometricShift_spec hβ.1 hA
  let x : ℝ := (q : ℝ) * traceKernel hβ (j : ℤ) * ((k * a : ℤ) : ℝ)
  have hx : |x| = ((q : ℝ) * |(a : ℝ)| * (β ^ j)⁻¹) * |(k : ℝ)| := by
    dsimp [x]
    rw [traceKernel_pos hβ (by omega : 0 < j), Int.cast_mul, abs_mul, abs_mul,
      abs_mul, abs_of_pos hqR, abs_of_pos (by positivity : 0 < (β ^ j)⁻¹)]
    ring
  have hxupper : |x| ≤ 1 / 4 := by
    apply (show |x| ≤ A * (β ^ j)⁻¹ from ?_).trans hhi
    rw [hx]
    calc
      _ ≤ ((q : ℝ) * |(a : ℝ)| * (β ^ j)⁻¹) * J :=
        mul_le_mul_of_nonneg_left hkJ (by positivity)
      _ = _ := by dsimp [A]; ring
  have hxlower : 1 / (4 * β * J) < |x| := by
    have hampl : A * (β ^ j)⁻¹ ≤ |x| * J := by
      rw [hx]
      have hh := mul_le_mul_of_nonneg_left hk1
        (show 0 ≤ ((q : ℝ) * |(a : ℝ)| * (β ^ j)⁻¹) * J by positivity)
      dsimp [A]
      nlinarith only [hh]
    have hh := hlo.trans_le hampl
    have he : 1 / (4 * β * J) = (1 / (4 * β)) / J := by ring
    rw [he]
    exact (div_lt_iff₀ hJ0).mpr hh
  have hcircle : ‖(x : UnitAddCircle)‖ = |x| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num : (1 : ℝ) ≠ 0)).mpr
      (by norm_num; linarith)
  change 1 ≤ j ∧ 1 / (4 * β * J) < ‖(x : UnitAddCircle)‖ ∧ ‖(x : UnitAddCircle)‖ ≤ 1 / 4
  rw [hcircle]
  exact ⟨hj, hxlower, hxupper⟩

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.unit_center_circle_gap
