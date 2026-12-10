import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.Pairs.Arithmetic.UnitResidueWindows
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceExteriorSources

/-! # A common finite source prefix for the full physical heights -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- the original conditional pair interface.
-/
theorem source_le_twice_physicalHeight (r : ℕ) (hr : 0 < r) (n : ℕ)
    (hhalf : 2 * d.exponent n ≤ n) :
    (n : ℤ) ≤ 2 * PartiallyActiveField.physicalHeight d r n := by
  have hrI : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hm : (n : ℤ) ≤ (r : ℤ) * n := le_mul_of_one_le_left (by positivity) hrI
  have hE : (2 : ℤ) * d.exponent n ≤ n := by exact_mod_cast hhalf
  unfold PartiallyActiveField.physicalHeight
  omega

/-- the original conditional pair interface.
-/
theorem physical_window_sources_eventually (r : ℕ) (hr : 0 < r) (J : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ 2 * Y →
      ∀ j : ℤ, j ≤ (J : ℤ) → ∀ n : ℕ,
        PartiallyActiveField.physicalHeight d r n = ((r * m : ℕ) : ℤ) + j →
          n ≤ ⌊6 * (r : ℝ) * Y⌋₊ := by
  obtain ⟨n₀, hn₀⟩ := d.eventually_twice_exponent_le ⌈d.C⌉₊ (Nat.le_ceil _)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (n₀ : ℝ),
    eventually_ge_atTop (J : ℝ)] with Y hY hnY hJY
  intro m hm j hj n hh
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hY0 : 0 ≤ Y := by linarith
  have hYmul : Y ≤ (r : ℝ) * Y := le_mul_of_one_le_left hY0 hrR
  apply Nat.le_floor
  by_cases hn : n < n₀
  · have hnR : (n : ℝ) ≤ n₀ := by exact_mod_cast hn.le
    nlinarith
  · have hb := d.source_le_twice_physicalHeight r hr n (hn₀ n (by omega))
    rw [hh] at hb
    have hbR : (n : ℝ) ≤ 2 * ((r : ℝ) * m + j) := by exact_mod_cast hb
    have hmR := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    have hjR : (j : ℝ) ≤ (r : ℝ) * Y :=
      (Int.cast_le.mpr hj).trans (hJY.trans hYmul)
    nlinarith

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
