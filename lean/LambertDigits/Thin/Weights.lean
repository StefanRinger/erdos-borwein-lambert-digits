import LambertDigits.Thin.SparseConstruction
import LambertDigits.Thin.WeightsBasis

/-! # Connecting the elementary product bound to the paper's ψ -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

theorem smallPrimeWeight_le_log {a z : ℕ} (ha : 1 ≤ a) :
    smallPrimeWeight z a ≤ Real.logb 2 (4 * (a : ℝ)) := by
  apply prime_weight_prod_le_log ha
  · intro p hp
    exact (mem_smallPrimes.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp
    exact (Finset.mem_filter.mp hp).2

theorem one_le_smallPrimeWeight (z a : ℕ) : 1 ≤ smallPrimeWeight z a := by
  apply Finset.one_le_prod₀
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (mem_smallPrimes.mp (Finset.mem_filter.mp hp).1).1.two_le
  exact (one_le_div (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)

theorem smallPrimeWeight_mono_of_dvd {z a b : ℕ} (hab : a ∣ b) :
    smallPrimeWeight z a ≤ smallPrimeWeight z b := by
  apply nat_weight_prod_mono
  · intro p hp
    obtain ⟨hpz, hpa⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpz, hpa.trans hab⟩
  · intro p hp
    exact (mem_smallPrimes.mp (Finset.mem_filter.mp hp).1).1.two_le

end LambertDigits.Thin
