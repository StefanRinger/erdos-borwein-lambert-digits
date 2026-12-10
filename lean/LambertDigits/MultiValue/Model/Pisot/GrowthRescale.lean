import LambertDigits.MultiValue.Model.Parameters
import LambertDigits.Normality.Divergence.Pisot.GrowthRescale

/-! A larger admissible local growth constant preserves the actual
coefficient sequence and all active scales. It provides the exact
auxiliary-base-two length needed by the bilateral Pisot cut. -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.MultiValueData
variable {rank : ℕ} {a : Fin rank → ℕ}

/-- Enlarging only the admissible growth
    constant leaves every local factor unchanged.
-/
def withGrowthPower (d : MultiValueData a) (r : ℝ) (hr : 1 ≤ r) : MultiValueData a := by
  have hK0 : 0 ≤ d.K := by linarith [d.two_le_K]
  have hK : d.K ≤ d.K ^ r := Real.self_le_rpow_of_one_le (by linarith [d.two_le_K]) hr
  exact { d with
    K := d.K ^ r
    two_le_K := d.two_le_K.trans hK
    value_le_K := fun b => (d.value_le_K b).trans hK
    G_growth := by
      intro p hp hS v
      exact (d.G_growth p hp hS v).trans (pow_le_pow_left₀ hK0 hK v)
    H_growth := by
      intro p hp v
      exact (d.H_growth p hp v).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0 hK v)
          (by linarith [d.one_le_C p hp])) }

/-- No exceptional coefficient is normalized.
-/
@[simp] theorem coeff_withGrowthPower (d : MultiValueData a) (r : ℝ) (hr : 1 ≤ r)
    (n : ℕ) : (d.withGrowthPower r hr).coeff n = d.coeff n := rfl

/-- The output scale is literally unchanged.
-/
@[simp] theorem activeScale_withGrowthPower (d : MultiValueData a) (r : ℝ) (hr : 1 ≤ r)
    (Y : ℝ) : (d.withGrowthPower r hr).activeScale Y = d.activeScale Y := rfl

/-- The actual dilation is unchanged.
-/
@[simp] theorem dilationNat_withGrowthPower (d : MultiValueData a) (r : ℝ) (hr : 1 ≤ r)
    (Y : ℕ) : (d.withGrowthPower r hr).dilationNat Y = d.dilationNat Y := rfl

/-- The actual retained word is unchanged.
-/
@[simp] theorem wordLengthNat_withGrowthPower (d : MultiValueData a) (r : ℝ) (hr : 1 ≤ r)
    (Y : ℕ) : (d.withGrowthPower r hr).wordLengthNat Y = d.wordLengthNat Y := rfl

/-- The prescribed exponent for the larger
    admissible growth constant.
-/
theorem tailExponent_withGrowthPower (d : MultiValueData a) (r : ℝ) (hr : 1 ≤ r) :
    (d.withGrowthPower r hr).tailExponent = d.tailExponent / r := by
  change log (3/2) / log (d.K ^ r) = (log (3/2) / log d.K) / r
  rw [Real.log_rpow (by linarith [d.two_le_K])]
  ring

/-- The exact positive power used to
    accommodate a stable spectral rate at least one half.
-/
theorem logTwo_div_cutRate_ge_one {c : ℝ} (hc : 0 < c) (hc2 : c ≤ log 2) :
    1 ≤ log 2 / c := (le_div_iff₀ hc).mpr (by simpa using hc2)

/-- Exact identification of the actual
    bilateral cut with the already constructed auxiliary-base-two length.
-/
theorem tailPaddingNat_withGrowthPower_cut (d : MultiValueData a)
    {c : ℝ} (hc : 0 < c) (hc2 : c ≤ log 2) (Y : ℕ) :
    (d.withGrowthPower (log 2 / c) (logTwo_div_cutRate_ge_one hc hc2)).tailPaddingNat 2 Y =
      ⌈4 * d.activeScale (Y : ℝ) / (d.tailExponent * c)⌉₊ := by
  change ⌈4 * (d.withGrowthPower (log 2 / c) (logTwo_div_cutRate_ge_one hc hc2)).activeScale (Y : ℝ) /
    ((d.withGrowthPower (log 2 / c) (logTwo_div_cutRate_ge_one hc hc2)).tailExponent * log (2 : ℝ))⌉₊ = _
  rw [activeScale_withGrowthPower, tailExponent_withGrowthPower]
  have h2 : log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  congr 1
  push_cast
  field_simp

#print axioms coeff_withGrowthPower
#print axioms activeScale_withGrowthPower
#print axioms tailExponent_withGrowthPower
#print axioms tailPaddingNat_withGrowthPower_cut
end LambertDigits.MultiValue.Model.MultiValueData
