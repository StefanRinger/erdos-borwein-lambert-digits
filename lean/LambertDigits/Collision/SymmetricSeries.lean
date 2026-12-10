import LambertDigits.Arithmetic.Model.Exceptions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Exact symmetric decomposition of a summable integer series

The finite central part and both
full tails are identified without interchanging limits.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

theorem tsum_int_symmetric {f : ℤ → ℂ} (hf : Summable f) (K : ℕ) :
    (∑' k : ℤ, f k) =
      (f 0 + ∑ b ∈ Icc 1 K, (f (b : ℤ) + f (-(b : ℤ)))) +
        ∑' n : ℕ, (f ((K + n + 1 : ℕ) : ℤ) + f (-((K + n + 1 : ℕ) : ℤ))) := by
  have hn : Summable (fun n : ℕ => f (n : ℤ)) :=
    hf.comp_injective (fun a b hab => by exact_mod_cast hab)
  have hp : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
    hf.comp_injective (fun a b hab => by
      have hh : (a : ℤ) = b := add_right_cancel hab
      exact_mod_cast hh)
  have hm : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hf.comp_injective (fun a b hab => by
      have hh : (a : ℤ) = b := add_right_cancel (neg_injective hab)
      exact_mod_cast hh)
  let g : ℕ → ℂ := fun n => f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))
  have hg : Summable g := hp.add hm
  have hstart : (∑' k : ℤ, f k) = f 0 + ∑' n : ℕ, g n := by
    rw [tsum_of_nat_of_neg_add_one hn hm, hn.tsum_eq_zero_add]
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    rw [add_assoc, ← hp.tsum_add hm]
  have hfinite : (∑ n ∈ range K, g n) =
      ∑ b ∈ Icc 1 K, (f (b : ℤ) + f (-(b : ℤ))) := by
    rw [LambertDigits.Arithmetic.Model.sum_Icc_one_eq_range_add_one]
    apply sum_congr rfl
    intro n hn
    simp only [g, Nat.cast_add, Nat.cast_one]
  have htail : (∑' n : ℕ, g (n + K)) =
      ∑' n : ℕ, (f ((K + n + 1 : ℕ) : ℤ) + f (-((K + n + 1 : ℕ) : ℤ))) := by
    apply tsum_congr
    intro n
    simp only [g, Nat.cast_add, Nat.cast_one]
    rw [add_comm (n : ℤ) (K : ℤ)]
  calc
    _ = f 0 + ∑' n : ℕ, g n := hstart
    _ = (f 0 + ∑ n ∈ range K, g n) + ∑' n : ℕ, g (n + K) := by
      rw [← hg.sum_add_tsum_nat_add K, add_assoc]
    _ = _ := by rw [hfinite, htail]

#print axioms tsum_int_symmetric

end LambertDigits.Collision
