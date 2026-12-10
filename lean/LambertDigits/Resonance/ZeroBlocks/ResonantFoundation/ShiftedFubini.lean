import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.WeightedPrimeTails

/-!
# Exact one-point reversal on a dyadic interval

Translation by a fixed shift is injective. Extending its image to (0,3N]
and then interchanging the two finite sums gives the global reversal bound.
The column geometry can therefore be used before any exceptional-set bound.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem shifted_sum_le_prefix {N j : ℕ} (hj : j ≤ N) (f : ℕ → ℝ)
    (hf : ∀ m ∈ Ioc 0 (3 * N), 0 ≤ f m) :
    (∑ n ∈ Ioc N (2 * N), f (n + j)) ≤ ∑ m ∈ Ioc 0 (3 * N), f m := by
  have hinj : Function.Injective (fun n : ℕ => n + j) := fun n m h => Nat.add_right_cancel h
  have hsub : (Ioc N (2 * N)).image (fun n => n + j) ⊆ Ioc 0 (3 * N) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    have hnB := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  calc
    _ = ∑ m ∈ (Ioc N (2 * N)).image (fun n => n + j), f m :=
      (sum_image (fun n hn m hm h => hinj h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun m hm hnot => hf m hm)

theorem shifted_double_sum_le {N : ℕ} (J : Finset ℕ) (hJ : ∀ j ∈ J, j ≤ N)
    (f : ℕ → ℕ → ℝ) (hf : ∀ m ∈ Ioc 0 (3 * N), ∀ j ∈ J, 0 ≤ f m j) :
    (∑ n ∈ Ioc N (2 * N), ∑ j ∈ J, f (n + j) j) ≤
      ∑ m ∈ Ioc 0 (3 * N), ∑ j ∈ J, f m j := by
  calc
    _ = ∑ j ∈ J, ∑ n ∈ Ioc N (2 * N), f (n + j) j := sum_comm
    _ ≤ ∑ j ∈ J, ∑ m ∈ Ioc 0 (3 * N), f m j :=
      sum_le_sum (fun j hj => shifted_sum_le_prefix (hJ j hj) (fun m => f m j)
        (fun m hm => hf m hm j hj))
    _ = _ := sum_comm

theorem shifted_union_count_le_columns {N : ℕ} (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j ≤ N) (A : ℕ → ℕ → Prop) [∀ m, DecidablePred (A m)] :
    ((((Ioc N (2 * N)).filter (fun n => ∃ j ∈ J, A (n + j) j)).card : ℕ) : ℝ) ≤
      ∑ m ∈ Ioc 0 (3 * N), (((J.filter (fun j => A m j)).card : ℕ) : ℝ) := by
  have hu := weighted_union_bound (Ioc N (2 * N)) J (fun _n => (1 : ℝ))
    (fun j n => A (n + j) j) (fun n hn => by norm_num)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hu
  have hr := shifted_double_sum_le J hJ (fun m j => if A m j then (1 : ℝ) else 0)
    (fun m hm j hj => by split_ifs <;> norm_num)
  rw [sum_comm] at hr
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hr
  exact hu.trans hr

theorem shifted_sum_le_column_budget {N : ℕ} (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j ≤ N) (f : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (hf : ∀ m ∈ Ioc 0 (3 * N), ∀ j ∈ J, 0 ≤ f m j)
    (hcolumn : ∀ m ∈ Ioc 0 (3 * N), (∑ j ∈ J, f m j) ≤ C m) :
    (∑ n ∈ Ioc N (2 * N), ∑ j ∈ J, f (n + j) j) ≤
      ∑ m ∈ Ioc 0 (3 * N), C m :=
  (shifted_double_sum_le J hJ f hf).trans (sum_le_sum hcolumn)

end LambertDigits.Digits.Foundation.Resonant
