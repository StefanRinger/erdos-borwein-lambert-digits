import LambertDigits.Pisot.Twist.BasicData
import Mathlib.Algebra.Ring.Int.Parity

/-! # The three periodic factors used in Corollary
-/

noncomputable section

namespace LambertDigits.Pisot.Twist

theorem chiOdd_periodic : Function.Periodic chiOdd (2 : ℤ) := by
  intro z
  simp [chiOdd, Int.odd_iff, Int.add_emod]

theorem chiOdd_periodic_four : Function.Periodic chiOdd (4 : ℤ) := by
  simpa using chiOdd_periodic.nat_mul 2

theorem chiFour_periodic : Function.Periodic chiFour (4 : ℤ) := by
  intro z
  apply congrArg (fun w : ZMod 4 => ZMod.χ₄ w)
  push_cast
  rw [show (4 : ZMod 4) = 0 by decide, add_zero]

theorem chiAlt_periodic : Function.Periodic chiAlt (2 : ℤ) := by
  intro z
  simp [chiAlt, Int.odd_iff, Int.add_emod]

theorem chiAlt_periodic_four : Function.Periodic chiAlt (4 : ℤ) := by
  simpa using chiAlt_periodic.nat_mul 2

theorem primeTwoCorrection_periodic (A : Set ℕ) :
    Function.Periodic (primeTwoCorrection A) (4 : ℤ) := by
  intro z
  simp [primeTwoCorrection, Int.add_emod]

theorem coprime_even_mod_ne_zero {r k : ℤ}
    (hk : k % 2 = 0) (hr : Int.gcd r k = 1) : r % 2 ≠ 0 := by
  obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hr
  intro hz
  have hm := congrArg (fun z : ℤ => z % 2) hab
  norm_num [Int.add_emod, Int.mul_emod, hz, hk] at hm

theorem odd_of_coprime_even {r k : ℤ} (hk : k % 2 = 0)
    (hr : Int.gcd r k = 1) : Odd r := by
  have hn := coprime_even_mod_ne_zero hk hr
  apply Int.odd_iff.mpr
  omega

theorem chiOdd_reducedNonzero : ReducedNonzero 2 chiOdd := by
  intro r hr
  have ho := odd_of_coprime_even (k := 2) (by norm_num) hr
  simp [chiOdd, ho]

theorem chiFour_nonzero_of_odd {z : ℤ} (hz : Odd z) : chiFour z ≠ 0 := by
  rw [chiFour, ZMod.χ₄_int_eq_if_mod_four]
  have hm := Int.odd_iff.mp hz
  simp only [hm, one_ne_zero, if_false]
  split_ifs <;> norm_num

theorem chiFour_reducedNonzero : ReducedNonzero 4 chiFour := by
  intro r hr
  exact chiFour_nonzero_of_odd (odd_of_coprime_even (k := 4) (by norm_num) hr)

theorem chiAlt_ne_zero (z : ℤ) : chiAlt z ≠ 0 := by
  unfold chiAlt
  split_ifs <;> norm_num

theorem chiAlt_reducedNonzero (k : ℕ) : ReducedNonzero k chiAlt :=
  fun r _ => chiAlt_ne_zero r

theorem chiOdd_abs_le_one (z : ℤ) : |(chiOdd z : ℝ)| ≤ 1 := by
  unfold chiOdd
  split_ifs <;> norm_num

theorem chiFour_abs_le_one (z : ℤ) : |(chiFour z : ℝ)| ≤ 1 := by
  have hc := ZMod.isQuadratic_χ₄ (z : ZMod 4)
  change chiFour z = 0 ∨ chiFour z = 1 ∨ chiFour z = -1 at hc
  rcases hc with hc | hc | hc <;> simp [hc]

theorem chiAlt_abs_eq_one (z : ℤ) : |(chiAlt z : ℝ)| = 1 := by
  unfold chiAlt
  split_ifs <;> norm_num

theorem chiFour_nat (n : ℕ) : chiFour (n : ℤ) = LambertDigits.NumberFields.Quadratic.chi4AF n := by
  simp [chiFour, LambertDigits.NumberFields.Quadratic.chi4AF]

theorem primeTwoCorrection_zero (A : Set ℕ) (hA : 2 ∉ A) :
    primeTwoCorrection A = 0 := by
  funext z
  simp [primeTwoCorrection, hA]

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.chiOdd_reducedNonzero
#print axioms LambertDigits.Pisot.Twist.chiFour_reducedNonzero
#print axioms LambertDigits.Pisot.Twist.chiAlt_reducedNonzero
