import LambertDigits.Pisot.Transfer.BilateralTruncation
import LambertDigits.Pisot.Transfer.ActiveReadMatrix

/-!
# The common rectangular cut as its literal signed reading sum

The positive reads are precisely the forward coefficients, and the zero
and negative reads are precisely the finite contracting part. This links
the common-cut M1/M3 construction to the affine model's actual read matrix.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

theorem sum_signedIcc_eq {E : Type*} [AddCommMonoid E] (F : ℤ → E) (H L : ℕ) :
    (∑ j ∈ Icc (-(H : ℤ)) (L : ℤ), F j) =
      (∑ j ∈ range L, F ((j + 1 : ℕ) : ℤ)) +
      ∑ j ∈ range (H + 1), F (-(j : ℤ)) := by
  have hpos : (∑ j ∈ range L, F ((j + 1 : ℕ) : ℤ)) =
      ∑ j ∈ (Icc (-(H : ℤ)) (L : ℤ)).filter (fun j => 0 < j), F j := by
    apply sum_bij (fun j _ => ((j + 1 : ℕ) : ℤ))
    · intro j hj
      simp only [mem_filter, mem_Icc, mem_range] at *
      omega
    · intro j hj k hk hjk
      omega
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      refine ⟨j.toNat - 1, ?_, ?_⟩
      · simp only [mem_range]
        omega
      · omega
    · intro j hj
      rfl
  have hneg : (∑ j ∈ range (H + 1), F (-(j : ℤ))) =
      ∑ j ∈ (Icc (-(H : ℤ)) (L : ℤ)).filter (fun j => ¬ 0 < j), F j := by
    apply sum_bij (fun (j : ℕ) _ => -(j : ℤ))
    · intro j hj
      simp only [mem_filter, mem_Icc, mem_range] at *
      omega
    · intro j hj k hk hjk
      omega
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      refine ⟨(-j).toNat, ?_, ?_⟩
      · simp only [mem_range]
        omega
      · omega
    · intro j hj
      rfl
  rw [hpos, hneg]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- Exact rectangular bilateral reading, including the contracting index zero. -/
theorem bilateralTruncatedPoint_eq_signedRead {q : ℕ} (β : ℝ) (u : ℕ → ℤ)
    (v : Fin q → ℝ) (b : ℕ → Fin q → ℝ) {m H : ℕ} (hH : H < m) (L : ℕ) :
    bilateralTruncatedPoint β u v b m L H =
      ∑ j ∈ Icc (-(H : ℤ)) (L : ℤ),
        (u ((m : ℤ) + j).toNat : ℝ) • bilateralReadKernel β v b j := by
  rw [bilateralTruncatedPoint_rectangular β u v b hH L, sum_signedIcc_eq]
  have hpos : (∑ j ∈ range L,
      (u ((m : ℤ) + ((j + 1 : ℕ) : ℤ)).toNat : ℝ) •
        bilateralReadKernel β v b ((j + 1 : ℕ) : ℤ)) =
      bilateralForwardCut β u m L • v := by
    unfold bilateralForwardCut
    rw [Finset.sum_smul]
    apply sum_congr rfl
    intro j hj
    rw [bilateralReadKernel_nat_pos β v b (Nat.succ_pos j), smul_smul]
    have hind : ((m : ℤ) + ((j + 1 : ℕ) : ℤ)).toNat = m + j + 1 := by omega
    rw [hind]
    simp only [betaPivotWeight, div_eq_mul_inv, one_mul]
  have hneg : (∑ j ∈ range (H + 1),
      (u ((m : ℤ) + -(j : ℤ)).toNat : ℝ) • bilateralReadKernel β v b (-(j : ℤ))) =
      -(∑ j ∈ range (H + 1), (u (m - j) : ℝ) • b j) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    rw [bilateralReadKernel_neg_nat, smul_neg]
    have hind : ((m : ℤ) + -(j : ℤ)).toNat = m - j := by omega
    rw [hind]
  rw [hpos, hneg, sub_eq_add_neg]

theorem active_bilateralTruncatedPoint_eq_signedRead {q : ℕ} (β : ℝ) (u f : ℕ → ℤ)
    (v : Fin q → ℝ) (b : ℕ → Fin q → ℝ) (c Y : ℝ) {m : ℕ}
    (hH : activeH f c Y < m) :
    bilateralTruncatedPoint β u v b m (activeEll f Y + activeH f c Y) (activeH f c Y) =
      ∑ j ∈ activeReadWindow f c Y,
        (u ((m : ℤ) + j).toNat : ℝ) • bilateralReadKernel β v b j :=
  bilateralTruncatedPoint_eq_signedRead β u v b hH _

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.bilateralTruncatedPoint_eq_signedRead
#print axioms LambertDigits.Pisot.Transfer.active_bilateralTruncatedPoint_eq_signedRead
