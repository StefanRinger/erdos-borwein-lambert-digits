import LambertDigits.Transcendence.LinearForms.HermiteNorms

/-!
# The two explicit constant comparisons in the Hermite inequality

These are purely real inequalities. The geometric circle bounds and all
analytic integral identities appear in the other modules.
-/

namespace LambertDigits.Transcendence.LinearForms

/-- The outer circle norm gives the required geometric decay. -/
theorem hermite_outer_remainder_numeric (ρ A : ℝ) (hρ : 0 < ρ) (hA : 0 ≤ A) (n : ℕ) :
    (3 * ρ) ^ n * (6 * ρ) * A / ((5 * ρ) ^ n * (4 * ρ)) ≤
      2 * A * (2 / 3 : ℝ) ^ n := by
  have heq : (3 * ρ) ^ n * (6 * ρ) * A / ((5 * ρ) ^ n * (4 * ρ)) =
      (3 / 2 : ℝ) * A * (3 / 5 : ℝ) ^ n := by
    rw [mul_pow, mul_pow, div_pow]
    field_simp [hρ.ne']
    ring
  rw [heq]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num : (3 / 2 : ℝ) ≤ 2) hA)
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 / 5 : ℝ) ≤ 2 / 3) n)
    (by positivity) (by positivity)

/-- The sum of small circles is bounded by 54^n δ, even without reserve factor five. -/
theorem hermite_small_interpolation_numeric (ρ k δ : ℝ)
    (hρ : 0 < ρ) (hk : 0 < k) (hδ : 0 ≤ δ) (hkρ : k ≤ ρ) (hρk : ρ ≤ 3 * k)
    (n : ℕ) :
    k * (3 * ρ) ^ n * δ / ((k / 6) ^ n * ρ) ≤ (54 : ℝ) ^ n * δ := by
  have heq : k * (3 * ρ) ^ n * δ / ((k / 6) ^ n * ρ) =
      (k / ρ) * δ * (18 * ρ / k) ^ n := by
    rw [mul_pow, div_pow, div_pow, mul_pow]
    field_simp [hρ.ne', hk.ne']
    rw [show (18 : ℝ) = 3 * 6 by norm_num, mul_pow]
    ring
  have hfrac : k / ρ ≤ 1 := (div_le_one hρ).mpr hkρ
  have hbase : 18 * ρ / k ≤ (54 : ℝ) := (div_le_iff₀ hk).mpr (by linarith)
  rw [heq]
  calc
    _ ≤ (1 : ℝ) * δ * 54 ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfrac hδ)
        (pow_le_pow_left₀ (by positivity) hbase n) (by positivity) (by positivity)
    _ = _ := by ring

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermite_outer_remainder_numeric
#print axioms LambertDigits.Transcendence.LinearForms.hermite_small_interpolation_numeric
