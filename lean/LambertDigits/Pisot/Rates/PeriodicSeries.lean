import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Finite formulas for eventually geometric series

`lem:parry-mixing`: the finite endpoint period reduces every
Parry density and its normalizer to finite sums and one denominator.
-/

noncomputable section
open Finset
namespace LambertDigits.Pisot.Rates

/-- A summable sequence with a geometric shift has the finite block formula. -/
theorem tsum_of_geometric_shift (f : ℕ → ℝ) (q : ℝ) (l : ℕ)
    (hf : Summable f) (hshift : ∀ n : ℕ, f (n+l) = q*f n) (hq : q ≠ 1) :
    ∑' n, f n = (∑ n ∈ range l, f n) / (1-q) := by
  have hsum := hf.sum_add_tsum_nat_add l
  simp_rw [hshift] at hsum
  rw [tsum_mul_left] at hsum
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hq))).mpr
  nlinarith

/-- The exact finite formula after a preperiod and a geometric period. -/
theorem tsum_of_eventually_geometric_shift (f : ℕ → ℝ) (q : ℝ) (j l : ℕ)
    (hf : Summable f) (hshift : ∀ n : ℕ, f (j+n+l) = q*f (j+n)) (hq : q ≠ 1) :
    ∑' n, f n = (∑ n ∈ range j, f n) +
      (∑ n ∈ range l, f (j+n)) / (1-q) := by
  have hs : Summable (fun n => f (j+n)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff j).mpr hf
  have ht := tsum_of_geometric_shift (fun n => f (j+n)) q l hs
    (fun n => by simpa only [Nat.add_assoc] using hshift n) hq
  have hsum := hf.sum_add_tsum_nat_add j
  simpa only [Nat.add_comm, ht] using hsum.symm

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.tsum_of_geometric_shift
#print axioms LambertDigits.Pisot.Rates.tsum_of_eventually_geometric_shift
