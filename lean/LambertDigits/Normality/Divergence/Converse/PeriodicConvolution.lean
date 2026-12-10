import LambertDigits.Normality.Divergence.PisotBilateral
import LambertDigits.Normality.Divergence.FractionalTail

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Converse

/-- Paper: transfer:periodic-approximation (Lemma A.10), a nonnegative fractional coefficient convolution. -/
theorem sum_shifted_prefix_le {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) {C : ℝ}
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, F n ≤ C * K) (N j : ℕ) :
    ∑ m ∈ Icc 1 N, F (m + j + 1) ≤ C * (N + j + 1 : ℕ) := by
  have hsub : (Icc 1 N).map (addRightEmbedding (j + 1)) ⊆ Icc 1 (N + j + 1) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
    simp only [addRightEmbedding_apply, mem_Icc] at *
    omega
  calc _ = ∑ n ∈ (Icc 1 N).map (addRightEmbedding (j + 1)), F n := by
        simp only [sum_map, addRightEmbedding_apply, Nat.add_assoc]
    _ ≤ ∑ n ∈ Icc 1 (N + j + 1), F n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hF _)
    _ ≤ _ := hmean _

/-- Paper: transfer:periodic-approximation (Lemma A.10), a nonnegative fractional coefficient convolution. -/
theorem summable_forward_convolution {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) {C : ℝ}
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, F n ≤ C * K)
    {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw : Summable (fun j : ℕ => ((j : ℝ) + 2) * w j)) (m : ℕ) :
    Summable (fun j : ℕ => F (m + j + 1) * w j) := by
  refine (hw.mul_left (C * ((m : ℝ) + 1))).of_nonneg_of_le
    (fun j => mul_nonneg (hF _) (hw0 j)) ?_
  intro j
  have hpoint : F (m + j + 1) ≤ C * (m + j + 1 : ℕ) := by
    calc
      _ ≤ ∑ n ∈ Icc 1 (m + j + 1), F n :=
        Finset.single_le_sum (fun _ _ => hF _)
          (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      _ ≤ _ := hmean _
  have hsize : ((m + j + 1 : ℕ) : ℝ) ≤
      ((m : ℝ) + 1) * ((j : ℝ) + 2) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) j)]
  calc
    _ ≤ (C * (m + j + 1 : ℕ)) * w j :=
      mul_le_mul_of_nonneg_right hpoint (hw0 j)
    _ ≤ (C * (((m : ℝ) + 1) * ((j : ℝ) + 2))) * w j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hC) (hw0 j)
    _ = (C * ((m : ℝ) + 1)) * (((j : ℝ) + 2) * w j) := by ring

/-- Paper: transfer:periodic-approximation (Lemma A.10), a nonnegative fractional coefficient convolution. -/
theorem sum_forward_convolution_le {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) {C : ℝ}
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, F n ≤ C * K)
    {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw : Summable (fun j : ℕ => ((j : ℝ) + 2) * w j))
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ m ∈ Icc 1 N, ∑' j : ℕ, F (m + j + 1) * w j) ≤
      C * N * ∑' j : ℕ, ((j : ℝ) + 2) * w j := by
  have hs (m : ℕ) := summable_forward_convolution hF hC hmean hw0 hw m
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmajor (j : ℕ) :
      (∑ m ∈ Icc 1 N, F (m + j + 1) * w j) ≤
        (C * N) * (((j : ℝ) + 2) * w j) := by
    rw [← Finset.sum_mul]
    calc
      _ ≤ (C * (N + j + 1 : ℕ)) * w j :=
        mul_le_mul_of_nonneg_right
          (sum_shifted_prefix_le hF hmean N j) (hw0 j)
      _ ≤ (C * N * ((j : ℝ) + 2)) * w j := by
        apply mul_le_mul_of_nonneg_right _ (hw0 j)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) j,
          mul_nonneg (sub_nonneg.mpr hNreal) (Nat.cast_nonneg (α := ℝ) j)]
      _ = _ := by ring
  calc
    _ = ∑' j : ℕ, ∑ m ∈ Icc 1 N, F (m + j + 1) * w j :=
      (Summable.tsum_finsetSum (fun m _ => hs m)).symm
    _ ≤ ∑' j : ℕ, (C * N) * (((j : ℝ) + 2) * w j) :=
      (summable_sum (fun m _ => hs m)).tsum_le_tsum hmajor (hw.mul_left (C * N))
    _ = C * N * ∑' j : ℕ, ((j : ℝ) + 2) * w j := tsum_mul_left

/-- Paper: transfer:periodic-approximation (Lemma A.10), a nonnegative fractional coefficient convolution. -/
theorem sum_backward_convolution_le {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) {C : ℝ}
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, F n ≤ C * K)
    {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w) (N : ℕ) :
    (∑ m ∈ Icc 1 N, ∑ j ∈ range m, F (m - j) * w j) ≤
      C * N * ∑' j : ℕ, w j := by
  have hcolumn (j : ℕ) :
      (∑ m ∈ Icc (j + 1) N, F (m - j)) ≤ C * N := by
    have hshift : (∑ m ∈ Icc (j + 1) N, F (m - j)) =
        ∑ n ∈ Icc 1 (N - j), F n := by
      apply sum_bij (fun m _ => m - j)
      · intro m hm
        simp only [mem_Icc] at *
        omega
      · intro m hm n hn hmn
        simp only [mem_Icc] at *
        omega
      · intro n hn
        refine ⟨n + j, ?_, by omega⟩
        simp only [mem_Icc] at *
        omega
      · intro m hm
        rfl
    rw [hshift]
    exact (hmean (N - j)).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.sub_le N j) hC)
  have htriangle :
      (∑ m ∈ Icc 1 N, ∑ j ∈ range m, F (m - j) * w j) =
        ∑ j ∈ range (N + 1), ∑ m ∈ Icc (j + 1) N,
          F (m - j) * w j := by
    have ht := (sum_Ico_Ico_comm' 0 (N + 1)
      (fun j m => F (m - j) * w j)).symm
    simp only [Nat.Ico_zero_eq_range] at ht
    simp only [Ico_add_one_right_eq_Icc] at ht
    rw [sum_range_eq_add_Ico
      (fun m => ∑ j ∈ range m, F (m - j) * w j)
      (Nat.succ_pos N)] at ht
    simpa only [range_zero, sum_empty, zero_add, Nat.succ_eq_add_one,
      Ico_add_one_right_eq_Icc] using ht
  rw [htriangle]
  calc
    _ ≤ ∑ j ∈ range (N + 1), (C * N) * w j := by
      apply sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hcolumn j) (hw0 j)
    _ = (C * N) * ∑ j ∈ range (N + 1), w j := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hw.sum_le_tsum _ (fun j _ => hw0 j)) (by positivity)

#check @sum_shifted_prefix_le
#print axioms sum_shifted_prefix_le

#check @summable_forward_convolution
#print axioms summable_forward_convolution

#check @sum_forward_convolution_le
#print axioms sum_forward_convolution_le

#check @sum_backward_convolution_le
#print axioms sum_backward_convolution_le
end LambertDigits.Normality.Divergence.Converse
