module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-! # Finite character prefixes with a sharp q bound

The finite character-sum bound is uniform in the length of the
prefix. Its right-hand side depends only on the modulus.
The proof uses finite sums and applies directly to
nonprincipal characters.
-/

public section

set_option autoImplicit false

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.SiegelWalfisz

private theorem sum_range_natCast_eq_sum_zmod {q : ℕ} [NeZero q]
    (f : ZMod q → ℂ) :
    (∑ n ∈ range q, f (n : ZMod q)) = ∑ z : ZMod q, f z := by
  refine sum_bij (fun n _ => (n : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro n hn m hm hnm
    have hv := congrArg ZMod.val hnm
    simpa only [ZMod.val_cast_of_lt (mem_range.mp hn),
      ZMod.val_cast_of_lt (mem_range.mp hm)] using hv
  · intro z _hz
    exact ⟨z.val, mem_range.mpr z.val_lt, ZMod.natCast_zmod_val z⟩
  · intro n _hn
    rfl

/-- The full period shifted by one also sums to zero. -/
theorem char_shift_sum_range_eq_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ n ∈ range q, χ ((n + 1 : ℕ) : ZMod q)) = 0 := by
  have hperiod : (∑ n ∈ range q, χ (n : ZMod q)) = 0 := by
    rw [sum_range_natCast_eq_sum_zmod]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hshift := Finset.sum_range_succ' (fun n : ℕ => χ (n : ZMod q)) q
  rw [Finset.sum_range_succ, hperiod] at hshift
  simpa only [Nat.cast_zero, ZMod.natCast_self, zero_add, add_eq_right] using hshift.symm

/-- The direct finite character adapter by strong induction. -/
theorem norm_char_shift_sum_le_q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod q)‖ ≤ (q : ℝ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ _n ∈ range N, (1 : ℝ) :=
          norm_sum_le_of_le (range N) (fun n _hn => χ.norm_le_one _)
        _ = (N : ℝ) := by simp
        _ ≤ (q : ℝ) := by exact_mod_cast hN.le
    · have hqN : q ≤ N := Nat.le_of_not_gt hN
      have hqpos : 0 < q := NeZero.pos q
      have hNpos : 0 < N := hqpos.trans_le hqN
      have hsmaller : N - q < N := Nat.sub_lt hNpos hqpos
      have hsplit : N = q + (N - q) := (Nat.add_sub_of_le hqN).symm
      rw [hsplit, Finset.sum_range_add, char_shift_sum_range_eq_zero χ hχ, zero_add]
      simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using ih (N - q) hsmaller

/-- Exactly the explicit original contract, without importing assumptions. -/
theorem character_partial_sum :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ N : ℕ, ‖∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod q)‖ ≤ (q : ℝ) := by
  intro q _hq χ hχ N
  exact norm_char_shift_sum_le_q χ hχ N

#print axioms char_shift_sum_range_eq_zero
#print axioms norm_char_shift_sum_le_q
#print axioms character_partial_sum

end LambertDigits.Primes.SiegelWalfisz
