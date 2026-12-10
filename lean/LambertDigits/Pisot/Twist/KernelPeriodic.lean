import LambertDigits.Pisot.Twist.KernelLiftArithmetic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Int

/-! # The actual maximum of the periodic factor -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Pisot.Twist

def periodicIntegerMax (k₀ : ℕ) (χ : ℤ → ℤ) : ℕ :=
  (Finset.range k₀).sup (fun r => (χ (r : ℤ)).natAbs)

theorem periodicIntegerMax_bound {k₀ : ℕ} (hk : 0 < k₀)
    {χ : ℤ → ℤ} (hχ : Function.Periodic χ (k₀ : ℤ)) (n : ℤ) :
    (χ n).natAbs ≤ periodicIntegerMax k₀ χ := by
  have hkz : (0 : ℤ) < k₀ := by exact_mod_cast hk
  have hmod0 : 0 ≤ n % (k₀ : ℤ) := Int.emod_nonneg _ (ne_of_gt hkz)
  have hmodlt : n % (k₀ : ℤ) < k₀ := Int.emod_lt_of_pos n hkz
  have hnat : (n % (k₀ : ℤ)).toNat < k₀ := by omega
  have hcast : (((n % (k₀ : ℤ)).toNat : ℕ) : ℤ) = n % (k₀ : ℤ) :=
    Int.toNat_of_nonneg hmod0
  have hmod : χ (n % (k₀ : ℤ)) = χ n := by
    rw [Int.emod_def]
    simpa only [Int.cast_id, mul_comm] using hχ.sub_int_mul_eq (n / (k₀ : ℤ)) (x := n)
  rw [← hmod, ← hcast]
  unfold periodicIntegerMax
  exact Finset.le_sup (s := Finset.range k₀) (f := fun r : ℕ => (χ (r : ℤ)).natAbs)
    (mem_range.mpr hnat)

theorem periodicIntegerMax_real_bound {k₀ : ℕ} (hk : 0 < k₀)
    {χ : ℤ → ℤ} (hχ : Function.Periodic χ (k₀ : ℤ)) (n : ℤ) :
    |(χ n : ℝ)| ≤ (periodicIntegerMax k₀ χ : ℝ) := by
  have h := periodicIntegerMax_bound hk hχ n
  have hc : ((χ n).natAbs : ℝ) ≤ (periodicIntegerMax k₀ χ : ℝ) := by exact_mod_cast h
  simpa only [Nat.cast_natAbs, Int.cast_abs] using hc

theorem integer_real_abs_ge_one {z : ℤ} (hz : z ≠ 0) : 1 ≤ |(z : ℝ)| := by
  have hpos : (0 : ℤ) < |z| := abs_pos.mpr hz
  have h : (1 : ℤ) ≤ |z| := by omega
  exact_mod_cast h

theorem periodicIntegerMax_pos {k₀ : ℕ} (hk : 0 < k₀)
    {χ : ℤ → ℤ} (hχ : Function.Periodic χ (k₀ : ℤ))
    (hunit : ∀ r : ℤ, Int.gcd r (k₀ : ℤ) = 1 → χ r ≠ 0) :
    0 < periodicIntegerMax k₀ χ := by
  have hχ1 : χ 1 ≠ 0 := hunit 1 (by simp)
  exact (Int.natAbs_pos.mpr hχ1).trans_le (periodicIntegerMax_bound hk hχ 1)

/-- Roughness and the reduced-residue hypothesis give precisely the lower
and upper bounds needed by the variable signed Poisson tower. -/
theorem rough_periodic_weight_bounds {D k₀ : ℕ} (hk : 0 < k₀) (hkD : k₀ ≤ D)
    {χ : ℤ → ℤ} (hχ : Function.Periodic χ (k₀ : ℤ))
    (hunit : ∀ r : ℤ, Int.gcd r (k₀ : ℤ) = 1 → χ r ≠ 0)
    {x : ℤ} (hx : ∀ p : ℕ, p.Prime → p ≤ D → ¬ (p : ℤ) ∣ x) :
    χ x ≠ 0 ∧ 1 ≤ |(χ x : ℝ)| ∧ |(χ x : ℝ)| ≤ (periodicIntegerMax k₀ χ : ℝ) := by
  have hn := hunit x (rough_int_gcd_eq_one hk hkD hx)
  exact ⟨hn, integer_real_abs_ge_one hn, periodicIntegerMax_real_bound hk hχ x⟩

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.periodicIntegerMax_real_bound
#print axioms LambertDigits.Pisot.Twist.rough_periodic_weight_bounds
