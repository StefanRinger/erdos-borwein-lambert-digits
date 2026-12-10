import LambertDigits.Correlation.Natural.Definitions

/-! # Exact natural sums at the correlation interface -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Correlation.Natural

/-- For modulus one, the natural interface sum is the ordinary prefix sum.
In particular there is no summand at `n = 0`. -/
theorem prog_sum_w1_prefix_eq (g₁ g₂ : ℕ → ℂ) (h N : ℕ) :
    LambertDigits.Correlation.Interface.progressionCorrelationSum g₁ g₂ (h : ℤ) 0 0 1 0 N =
      ∑ n ∈ Finset.Icc 1 N, g₁ (n + h) * g₂ n := by
  have hfilt : (Finset.Ioc 0 N).filter
      (fun n : ℕ => (n : ℤ) % (1 : ℤ) = (0 : ℤ) % (1 : ℤ)) =
      Finset.Icc 1 N := by
    have hf : (Finset.Ioc 0 N).filter
        (fun n : ℕ => (n : ℤ) % (1 : ℤ) = (0 : ℤ) % (1 : ℤ)) =
        Finset.Ioc 0 N := by
      apply Finset.filter_true_of_mem
      intro n _
      simp
    rw [hf]
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  unfold LambertDigits.Correlation.Interface.progressionCorrelationSum
  simp only [Nat.cast_one, hfilt]
  apply Finset.sum_congr rfl
  intro n hn
  have hnpos : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_int : (0 : ℤ) < (n : ℤ) := by omega
  have hnh_int : (0 : ℤ) < (n : ℤ) + (h : ℤ) := by omega
  simp only [LambertDigits.Correlation.Interface.extendByZero, hn_int, hnh_int, ↓reduceIte, add_zero]
  have htoNat1 : ((n : ℤ) + (h : ℤ)).toNat = n + h := by omega
  have htoNat2 : ((n : ℤ)).toNat = n := by omega
  rw [htoNat1, htoNat2]

/-- Both sums agree exactly also on the dyadic interval. -/
theorem prog_sum_w1_dyadic_eq (g₁ g₂ : ℕ → ℂ) (h U V : ℕ) :
    LambertDigits.Correlation.Interface.progressionCorrelationSum g₁ g₂ (h : ℤ) 0 0 1 U V =
      ∑ n ∈ Finset.Ioc U V, g₁ (n + h) * g₂ n := by
  have hfilt : (Finset.Ioc U V).filter
      (fun n : ℕ => (n : ℤ) % (1 : ℤ) = (0 : ℤ) % (1 : ℤ)) =
      Finset.Ioc U V := by
    apply Finset.filter_true_of_mem
    intro n _
    simp
  unfold LambertDigits.Correlation.Interface.progressionCorrelationSum
  simp only [Nat.cast_one, hfilt]
  apply Finset.sum_congr rfl
  intro n hn
  have hnpos : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
  have hn_int : (0 : ℤ) < (n : ℤ) := by omega
  have hnh_int : (0 : ℤ) < (n : ℤ) + (h : ℤ) := by omega
  simp only [LambertDigits.Correlation.Interface.extendByZero, hn_int, hnh_int, ↓reduceIte, add_zero]
  have htoNat1 : ((n : ℤ) + (h : ℤ)).toNat = n + h := by omega
  have htoNat2 : ((n : ℤ)).toNat = n := by omega
  rw [htoNat1, htoNat2]

#print axioms prog_sum_w1_prefix_eq
#print axioms prog_sum_w1_dyadic_eq

end LambertDigits.Correlation.Natural
