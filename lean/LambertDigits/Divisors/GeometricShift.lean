import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! # The common geometric shift for both coefficient comparisons

The least suitable power is specified by the ceiling of a logarithm;
the strict lower endpoint and the logarithmic shift bound are retained.
-/

noncomputable section

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: the first exponent at which the positive
geometric coefficient has size at most one quarter. -/
def geometricShift (β A : ℝ) : ℕ := ⌈Real.logb β (4 * A)⌉₊

/-- The selected exponent has the exact gap required in both comparisons. -/
theorem geometricShift_spec {β A : ℝ} (hβ : 1 < β) (hA : 1 ≤ A) :
    1 ≤ geometricShift β A ∧
      1 / (4 * β) < A * (β ^ geometricShift β A)⁻¹ ∧
      A * (β ^ geometricShift β A)⁻¹ ≤ 1 / 4 ∧
      (geometricShift β A : ℝ) ≤ Real.logb β (4 * A) + 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hx : 0 < Real.logb β (4 * A) := Real.logb_pos hβ (by linarith)
  have hj : 1 ≤ geometricShift β A := Nat.one_le_ceil_iff.mpr hx
  have hupper : (geometricShift β A : ℝ) < Real.logb β (4 * A) + 1 :=
    Nat.ceil_lt_add_one hx.le
  have hpow0 : 0 < β ^ geometricShift β A := pow_pos hβ0 _
  have hlo : 4 * A ≤ β ^ geometricShift β A := by
    have hh := (Real.logb_le_iff_le_rpow hβ (by positivity : 0 < 4 * A)).mp
      (Nat.le_ceil (Real.logb β (4 * A)))
    simpa only [Real.rpow_natCast, geometricShift] using hh
  have hhi : β ^ geometricShift β A < 4 * A * β := by
    have hh := Real.rpow_lt_rpow_of_exponent_lt hβ hupper
    rw [Real.rpow_add hβ0, Real.rpow_logb hβ0 hβ.ne' (by positivity), Real.rpow_one] at hh
    simpa only [Real.rpow_natCast] using hh
  refine ⟨hj, ?_, ?_, hupper.le⟩
  · rw [← div_eq_mul_inv]
    apply (div_lt_div_iff₀ (by positivity : 0 < 4 * β) hpow0).mpr
    nlinarith only [hhi]
  · rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ hpow0 (by norm_num : (0 : ℝ) < 4)).mpr
    nlinarith only [hlo]

/-- Any earlier exponent has not yet reached the one-quarter threshold. -/
theorem geometricShift_minimal {β A : ℝ} (hβ : 1 < β) (hA : 1 ≤ A)
    {k : ℕ} (hk : k < geometricShift β A) :
    1 / 4 < A * (β ^ k)⁻¹ := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hlog : (k : ℝ) < Real.logb β (4 * A) := Nat.lt_ceil.mp hk
  have hpow : β ^ k < 4 * A := by
    have hh := (Real.lt_logb_iff_rpow_lt hβ (by linarith : 0 < 4 * A)).mp hlog
    simpa only [Real.rpow_natCast] using hh
  rw [← div_eq_mul_inv]
  apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (pow_pos hβ0 k)).mpr
  nlinarith only [hpow]

/-- A direct existential version for either comparison argument. -/
theorem exists_geometric_shift {β A : ℝ} (hβ : 1 < β) (hA : 1 ≤ A) :
    ∃ j : ℕ, 1 ≤ j ∧ 1 / (4 * β) < A * (β ^ j)⁻¹ ∧
      A * (β ^ j)⁻¹ ≤ 1 / 4 ∧ (j : ℝ) ≤ Real.logb β (4 * A) + 1 :=
  ⟨geometricShift β A, geometricShift_spec hβ hA⟩

#print axioms geometricShift_spec
#print axioms geometricShift_minimal
#print axioms exists_geometric_shift

end LambertDigits.Divisors
