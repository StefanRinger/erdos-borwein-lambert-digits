import LambertDigits.Foundations.Canonical.Pisot_Geometry.ApproximationAssembly
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Sparse coefficient support and actual convolution means

The assumptions below concern only the arithmetic coefficients.  In particular,
no torus convergence, normality, or cancellation statement is assumed.
-/

noncomputable section

open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Pisot.Transfer

def coefficientSupportCount (u : ℕ → ℤ) (N : ℕ) : ℕ :=
  ((Icc 1 N).filter (fun n => u n ≠ 0)).card

def SparseCoefficientSupport (u : ℕ → ℤ) : Prop :=
  Tendsto (fun N : ℕ => (coefficientSupportCount u N : ℝ) / N) atTop (𝓝 0)

def coefficientSupportIndicator (u : ℕ → ℤ) (n : ℕ) : ℝ :=
  if u n = 0 then 0 else 1

theorem coefficientSupportIndicator_nonneg (u : ℕ → ℤ) (n : ℕ) :
    0 ≤ coefficientSupportIndicator u n := by
  simp only [coefficientSupportIndicator]
  split_ifs <;> norm_num

theorem sum_coefficientSupportIndicator (u : ℕ → ℤ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, coefficientSupportIndicator u n) =
      (coefficientSupportCount u N : ℝ) := by
  classical
  calc
    _ = ∑ n ∈ (Icc 1 N).filter (fun n => u n ≠ 0), (1 : ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      by_cases h : u n = 0 <;> simp [coefficientSupportIndicator, h]
    _ = _ := by simp [coefficientSupportCount]

theorem sum_support_forward_le (u : ℕ → ℤ) (N j : ℕ) :
    (∑ m ∈ Icc 1 N, coefficientSupportIndicator u (m + j + 1)) ≤
      (coefficientSupportCount u (N + j + 1) : ℝ) := by
  classical
  have hsub : (Icc 1 N).map (addRightEmbedding (j + 1)) ⊆ Icc 1 (N + j + 1) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
    simp only [addRightEmbedding_apply, mem_Icc] at *
    omega
  calc
    _ = ∑ n ∈ (Icc 1 N).map (addRightEmbedding (j + 1)),
        coefficientSupportIndicator u n := by
      simp only [sum_map, addRightEmbedding_apply, Nat.add_assoc]
    _ ≤ ∑ n ∈ Icc 1 (N + j + 1), coefficientSupportIndicator u n :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => coefficientSupportIndicator_nonneg u n)
    _ = _ := sum_coefficientSupportIndicator u _

theorem sum_backward_column {a : ℕ → ℝ} (N j : ℕ) :
    (∑ m ∈ Icc 1 N, if j < m then a (m - j) else 0) =
      ∑ n ∈ Icc 1 (N - j), a n := by
  classical
  rw [← sum_filter]
  have hfilter : (Icc 1 N).filter (fun m => j < m) = Icc (j + 1) N := by
    ext m
    simp only [mem_filter, mem_Icc]
    omega
  rw [hfilter]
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

theorem sum_support_backward_le (u : ℕ → ℤ) (N j : ℕ) :
    (∑ m ∈ Icc 1 N,
      if j < m then coefficientSupportIndicator u (m - j) else 0) ≤
        (coefficientSupportCount u N : ℝ) := by
  rw [sum_backward_column]
  calc
    _ ≤ ∑ n ∈ Icc 1 N, coefficientSupportIndicator u n :=
      sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc le_rfl (Nat.sub_le N j))
        (fun n _ _ => coefficientSupportIndicator_nonneg u n)
    _ = _ := sum_coefficientSupportIndicator u N

theorem tendsto_nat_add_div_self (k : ℕ) :
    Tendsto (fun N : ℕ => ((N + k : ℕ) : ℝ) / N) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [Nat.cast_add, add_div, div_self hN0]

theorem SparseCoefficientSupport.forward_majorant {u : ℕ → ℤ}
    (hu : SparseCoefficientSupport u) (j : ℕ) :
    Tendsto (fun N : ℕ => (coefficientSupportCount u (N + j + 1) : ℝ) / N)
      atTop (𝓝 0) := by
  have hs := hu.comp (tendsto_add_atTop_nat (j + 1))
  have h := hs.mul (tendsto_nat_add_div_self (j + 1))
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  dsimp only [Function.comp_def]
  have hK0 : ((N + (j + 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : N + (j + 1) ≠ 0)
  rw [div_mul_div_cancel₀ hK0]
  simp only [Nat.add_assoc]

/-- A bounded response at each fixed forward coefficient has vanishing mean.
The response may also depend on the sample index, but its support is literal. -/
theorem support_forward_mean_zero {u : ℕ → ℤ} (hu : SparseCoefficientSupport u)
    (j : ℕ) {f : ℕ → ℝ} (hf0 : ∀ m, 0 ≤ f m)
    (hf : ∀ m, f m ≤ coefficientSupportIndicator u (m + j + 1)) :
    Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, f m) / N) atTop (𝓝 0) := by
  apply squeeze_zero (fun N => div_nonneg (sum_nonneg (fun m _ => hf0 m))
      (Nat.cast_nonneg N)) _ (hu.forward_majorant j)
  intro N
  exact div_le_div_of_nonneg_right
    ((sum_le_sum (fun m _ => hf m)).trans (sum_support_forward_le u N j))
    (Nat.cast_nonneg N)

theorem support_backward_mean_zero {u : ℕ → ℤ} (hu : SparseCoefficientSupport u)
    (j : ℕ) {f : ℕ → ℝ} (hf0 : ∀ m, 0 ≤ f m)
    (hf : ∀ m, f m ≤ if j < m then coefficientSupportIndicator u (m - j) else 0) :
    Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, f m) / N) atTop (𝓝 0) := by
  apply squeeze_zero (fun N => div_nonneg (sum_nonneg (fun m _ => hf0 m))
      (Nat.cast_nonneg N)) _ hu
  intro N
  exact div_le_div_of_nonneg_right
    ((sum_le_sum (fun m _ => hf m)).trans (sum_support_backward_le u N j))
    (Nat.cast_nonneg N)

/-- Tannery's theorem applied to the actual bounded forward responses.
The majorant is exactly the existing first-moment convolution majorant. -/
theorem sparse_forward_response_mean_zero {u : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(u n : ℝ)| ≤ C * K)
    (hu : SparseCoefficientSupport u)
    {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw : Summable (fun j : ℕ => ((j : ℝ) + 2) * w j))
    {f : ℕ → ℕ → ℝ} (hf0 : ∀ m j, 0 ≤ f m j)
    (hfs : ∀ m j, f m j ≤ coefficientSupportIndicator u (m + j + 1))
    (hfw : ∀ m j, f m j ≤ |(u (m + j + 1) : ℝ)| * w j) :
    Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, ∑' j : ℕ, f m j) / N)
      atTop (𝓝 0) := by
  have hrow (m : ℕ) : Summable (f m) :=
    (LambertDigits.Pisot.Geometry.summable_abs_forward_convolution hC hmean hw0 hw m).of_nonneg_of_le
      (hf0 m) (hfw m)
  have hpoint (j : ℕ) := support_forward_mean_zero hu j (fun m => hf0 m j)
    (fun m => hfs m j)
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ j,
      ‖(∑ m ∈ Icc 1 N, f m j) / N‖ ≤ C * (((j : ℝ) + 2) * w j) := by
    filter_upwards [eventually_ge_atTop 1] with N hN j
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (sum_nonneg (fun m _ => hf0 m j)) hN0.le)]
    apply (div_le_iff₀ hN0).mpr
    calc
      _ ≤ ∑ m ∈ Icc 1 N, |(u (m + j + 1) : ℝ)| * w j :=
        sum_le_sum (fun m _ => hfw m j)
      _ = (∑ m ∈ Icc 1 N, |(u (m + j + 1) : ℝ)|) * w j :=
        (sum_mul _ _ _).symm
      _ ≤ (C * (N + j + 1 : ℕ)) * w j :=
        mul_le_mul_of_nonneg_right
          (LambertDigits.Averages.sum_abs_shifted_prefix_le hmean N j) (hw0 j)
      _ ≤ (C * ((N : ℝ) * ((j : ℝ) + 2))) * w j := by
        apply mul_le_mul_of_nonneg_right _ (hw0 j)
        apply mul_le_mul_of_nonneg_left _ hC
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) j,
          mul_nonneg (sub_nonneg.mpr hN1) (Nat.cast_nonneg (α := ℝ) j)]
      _ = _ := by ring
  have ht := tendsto_tsum_of_dominated_convergence (hw.mul_left C) hpoint hdom
  simp only [tsum_zero] at ht
  apply ht.congr
  intro N
  rw [tsum_div_const]
  congr 1
  exact Summable.tsum_finsetSum (fun m _ => hrow m)

theorem sparse_backward_response_mean_zero {u : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(u n : ℝ)| ≤ C * K)
    (hu : SparseCoefficientSupport u)
    {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w)
    {f : ℕ → ℕ → ℝ} (hf0 : ∀ m j, 0 ≤ f m j)
    (hfs : ∀ m j, f m j ≤ if j < m then coefficientSupportIndicator u (m - j) else 0)
    (hfw : ∀ m j, f m j ≤ if j < m then |(u (m - j) : ℝ)| * w j else 0) :
    Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, ∑' j : ℕ, f m j) / N)
      atTop (𝓝 0) := by
  have hrow (m : ℕ) : Summable (f m) := by
    apply summable_of_ne_finset_zero (s := range m)
    intro j hj
    have hnot : ¬j < m := by simpa only [mem_range] using hj
    exact le_antisymm (by simpa only [if_neg hnot] using hfs m j) (hf0 m j)
  have hpoint (j : ℕ) := support_backward_mean_zero hu j (fun m => hf0 m j)
    (fun m => hfs m j)
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ j,
      ‖(∑ m ∈ Icc 1 N, f m j) / N‖ ≤ C * w j := by
    filter_upwards [eventually_ge_atTop 1] with N hN j
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (sum_nonneg (fun m _ => hf0 m j)) hN0.le)]
    apply (div_le_iff₀ hN0).mpr
    calc
      _ ≤ ∑ m ∈ Icc 1 N,
          if j < m then |(u (m - j) : ℝ)| * w j else 0 :=
        sum_le_sum (fun m _ => hfw m j)
      _ = (∑ n ∈ Icc 1 (N - j), |(u n : ℝ)|) * w j := by
        rw [sum_backward_column (a := fun n => |(u n : ℝ)| * w j) N j, sum_mul]
      _ ≤ (C * (N - j : ℕ)) * w j := mul_le_mul_of_nonneg_right (hmean _) (hw0 j)
      _ ≤ (C * N) * w j := by
        apply mul_le_mul_of_nonneg_right _ (hw0 j)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N j) hC
      _ = _ := by ring
  have ht := tendsto_tsum_of_dominated_convergence (hw.mul_left C) hpoint hdom
  simp only [tsum_zero] at ht
  apply ht.congr
  intro N
  rw [tsum_div_const]
  congr 1
  exact Summable.tsum_finsetSum (fun m _ => hrow m)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.sparse_forward_response_mean_zero
#print axioms LambertDigits.Pisot.Transfer.sparse_backward_response_mean_zero
