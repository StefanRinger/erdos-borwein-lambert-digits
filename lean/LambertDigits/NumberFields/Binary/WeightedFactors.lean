import LambertDigits.NumberFields.Binary.LawFoundations
import LambertDigits.MultiValue.Model.Class

/-! # Exact conversion from multi-value factors to weighted binary factors -/
noncomputable section
open scoped Classical
namespace LambertDigits.NumberFields.Binary.Law

/-- The conversion retains every local factor and every exceptional value. -/
def weightedFactorsOfMultiValue {r a : ℕ} {value : Fin r → ℕ}
    (d : LambertDigits.MultiValue.Model.MultiValueData value) (ha : 2 ≤ a)
    (multiplier : ℕ → ℕ) (bound : ℕ)
    (hpos : ∀ p ∈ d.P₀, 0 < multiplier p)
    (hle : ∀ p ∈ d.P₀, multiplier p ≤ bound)
    (hvalue : ∀ p ∈ d.P₀, d.G p 1 = a ^ multiplier p)
    (κ : ℝ) (hκ : 0 < κ) (hmertens : LambertDigits.Resonance.ZeroBlocks.ActiveMertens d.P₀ κ) :
    PartiallyActiveFactors a where
  two_le_a := ha
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P₀ := d.P₀
  P₀_prime := d.P₀_prime
  P₀_disjoint := d.P₀_disjoint
  primeMultiplier := multiplier
  primeMultiplier_pos := hpos
  maxMultiplier := bound
  primeMultiplier_le := hle
  G := fun p v => (d.G p v : ℤ)
  H := d.H
  G_zero := by intro p hp hnot; simp only [d.G_zero p hp hnot, Nat.cast_one]
  G_one_active := by intro p hp; exact_mod_cast hvalue p hp
  G_one_inactive := by
    intro p hp hnot hinactive
    simp only [d.G_one_inactive p hp hnot hinactive, Nat.cast_one]
  H_zero := d.H_zero
  K := d.K
  two_le_K := d.two_le_K
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hnot v
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (d.G p v) :
      (0 : ℝ) ≤ (d.G p v : ℝ))] using d.G_growth p hp hnot v
  H_growth := d.H_growth
  κ₀ := κ
  κ₀_pos := hκ
  active_mertens := hmertens

end LambertDigits.NumberFields.Binary.Law
