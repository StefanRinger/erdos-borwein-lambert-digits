import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite odd-prime square sum for the corresponding statement(a).
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the elementary
telescoping majorant for the odd reciprocal-square tail. -/
theorem oddSquareTelescopingStep {a : ℝ} (ha : 0 < a) :
    1 / (a + 2) ^ 2 ≤ 1 / (2 * a) - 1 / (2 * (a + 2)) := by
  have ha2 : 0 < a + 2 := by linarith
  calc
    _ ≤ 1 / (a * (a + 2)) := by
      apply one_div_le_one_div_of_le (mul_pos ha ha2)
      nlinarith
    _ = _ := by field_simp; ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), an exact finite
telescoping upper bound starting at the odd integer five. -/
theorem oddReciprocalSquareTailLe (n : ℕ) :
    (∑ i ∈ range n, (1 : ℝ) / (2 * (i : ℝ) + 5) ^ 2) ≤
      1 / 6 - 1 / (2 * (2 * (n : ℝ) + 3)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [sum_range_succ]
      have h := oddSquareTelescopingStep
        (a := 2 * (n : ℝ) + 3) (by positivity)
      have he : 2 * (n : ℝ) + 3 + 2 = 2 * (n : ℝ) + 5 := by ring
      rw [he] at h
      push_cast
      have he' : 2 * ((n : ℝ) + 1) + 3 = 2 * (n : ℝ) + 5 := by ring
      rw [he']
      linarith

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), every finite
initial sum over odd integers at least three is at most five eighteenths. -/
theorem oddReciprocalSquareRangeLe (n : ℕ) :
    (∑ i ∈ range n, (1 : ℝ) / (2 * (i : ℝ) + 3) ^ 2) ≤ 5 / 18 := by
  cases n with
  | zero => norm_num
  | succ n =>
      rw [sum_range_succ']
      have he : (∑ i ∈ range n, (1 : ℝ) / (2 * ((i + 1 : ℕ) : ℝ) + 3) ^ 2) =
          ∑ i ∈ range n, (1 : ℝ) / (2 * (i : ℝ) + 5) ^ 2 := by
        apply sum_congr rfl
        intro i hi
        congr 2
        push_cast
        ring
      rw [he]
      norm_num only [Nat.cast_zero, mul_zero, zero_add]
      have h := oddReciprocalSquareTailLe n
      have hpos : 0 ≤ (1 : ℝ) / (2 * (2 * (n : ℝ) + 3)) := by positivity
      linarith

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the finite sum
over the actual odd primes. No infinite Euler product is used. -/
theorem oddPrimeReciprocalSquareSumLe (P : ℕ) :
    (∑ p ∈ P.primesLE.erase 2, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 5 / 18 := by
  let e : ℕ → ℕ := fun p => (p - 3) / 2
  have hid {p : ℕ} (hp : p ∈ P.primesLE.erase 2) : 2 * e p + 3 = p := by
    have hpP := Nat.prime_of_mem_primesLE (mem_erase.mp hp).2
    have hp2 := (mem_erase.mp hp).1
    have hodd := hpP.mod_two_eq_one_iff_ne_two.mpr hp2
    have hp3 : 3 ≤ p := hpP.odd_iff.mp (hpP.odd_of_ne_two hp2)
    dsimp [e]
    omega
  have hinj : Set.InjOn e (P.primesLE.erase 2 : Set ℕ) := by
    intro p hp q hq he
    have hp' := hid hp
    have hq' := hid hq
    omega
  have hsub : (P.primesLE.erase 2).image e ⊆ range (P + 1) := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    have hpP := (Nat.mem_primesLE.mp (mem_erase.mp hp).2).1
    have hp' := hid hp
    exact mem_range.mpr (by omega)
  have hsum : (∑ p ∈ P.primesLE.erase 2, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      ∑ i ∈ range (P + 1), (1 : ℝ) / (2 * (i : ℝ) + 3) ^ 2 := by
    apply Finset.sum_le_sum_of_injOn e hinj hsub
    · intro p hp
      have hr : 2 * (e p : ℝ) + 3 = p := by exact_mod_cast hid hp
      rw [hr]
    · intro i hi hnot
      positivity
  exact hsum.trans (oddReciprocalSquareRangeLe (P + 1))

end LambertDigits.Applications.Extensions
