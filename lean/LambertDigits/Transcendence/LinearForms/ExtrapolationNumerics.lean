import LambertDigits.Transcendence.LinearForms.Parameter

/-!
# Explicit scalar conclusion of the Hermite estimate

The proofs use only 1+x≤exp x; in particular, no approximated logarithms.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

/-- The two geometric factors require only the elementary exponential bound. -/
theorem cw_interpolation_power_bounds (n : ℕ) :
    ((2 : ℝ) / 3) ^ n ≤ Real.exp (-(n : ℝ) / 3) ∧
      (54 : ℝ) ^ n ≤ Real.exp (53 * (n : ℝ)) := by
  have hsmall : (2 : ℝ) / 3 ≤ Real.exp (-(1 : ℝ) / 3) := by
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 3)]
  have hlarge : (54 : ℝ) ≤ Real.exp 53 := by
    linarith [Real.add_one_le_exp (53 : ℝ)]
  constructor
  · calc
      ((2 : ℝ) / 3) ^ n ≤ Real.exp (-(1 : ℝ) / 3) ^ n :=
        pow_le_pow_left₀ (by norm_num) hsmall n
      _ = Real.exp ((n : ℝ) * (-(1 : ℝ) / 3)) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-(n : ℝ) / 3) := by congr 1; ring
  · calc
      (54 : ℝ) ^ n ≤ Real.exp 53 ^ n := pow_le_pow_left₀ (by norm_num) hlarge n
      _ = Real.exp ((n : ℝ) * 53) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (53 * (n : ℝ)) := by rw [mul_comm]

/-- The Hermite error and an additional comparison error together fit within the target reserve. -/
theorem cw_interpolation_numeric {A Y Z : ℝ} {n : ℕ}
    (hA : A ≤ Z / 144) (hY : 90 * Z ≤ Y) (hZ : 1000 ≤ Z)
    (hnlo : Z / 12 ≤ (n : ℝ)) (hnup : (n : ℝ) ≤ Z / 2)
    (ε : ℝ) (hε : ε ≤ Real.exp (-Y / 3)) :
    2 * Real.exp A * ((2 : ℝ) / 3) ^ n +
        5 * (54 : ℝ) ^ n * Real.exp (-Y / 3) + ε ≤
      Real.exp (-Z / 1000) := by
  obtain ⟨hsmall, hlarge⟩ := cw_interpolation_power_bounds n
  have htwo : (2 : ℝ) ≤ Real.exp (Z / 96) := by
    linarith [Real.add_one_le_exp (Z / 96)]
  have hfive : (5 : ℝ) ≤ Real.exp Z := by
    linarith [Real.add_one_le_exp Z]
  have hthree : (3 : ℝ) ≤ Real.exp (Z / 96 - Z / 1000) := by
    linarith [Real.add_one_le_exp (Z / 96 - Z / 1000)]
  have hfirst : 2 * Real.exp A * ((2 : ℝ) / 3) ^ n ≤ Real.exp (-Z / 96) := by
    calc
      _ ≤ Real.exp (Z / 96) * Real.exp A * Real.exp (-(n : ℝ) / 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_right htwo (Real.exp_pos A).le)
          hsmall (by positivity) (by positivity)
      _ = Real.exp (Z / 96 + A - (n : ℝ) / 3) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-Z / 96) := Real.exp_le_exp.mpr (by linarith)
  have hsecond : 5 * (54 : ℝ) ^ n * Real.exp (-Y / 3) ≤ Real.exp (-Z / 96) := by
    calc
      _ ≤ Real.exp Z * Real.exp (53 * (n : ℝ)) * Real.exp (-Y / 3) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hfive hlarge (by positivity) (by positivity))
          (Real.exp_pos _).le
      _ = Real.exp (Z + 53 * (n : ℝ) - Y / 3) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-Z / 96) := Real.exp_le_exp.mpr (by linarith)
  have hthird : ε ≤ Real.exp (-Z / 96) :=
    hε.trans (Real.exp_le_exp.mpr (by linarith))
  calc
    _ ≤ 3 * Real.exp (-Z / 96) := by linarith
    _ ≤ Real.exp (Z / 96 - Z / 1000) * Real.exp (-Z / 96) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = Real.exp (-Z / 1000) := by
      rw [← Real.exp_add]
      congr 1
      ring

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cw_interpolation_power_bounds
#print axioms LambertDigits.Transcendence.LinearForms.cw_interpolation_numeric
