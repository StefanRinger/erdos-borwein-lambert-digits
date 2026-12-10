import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A finite lower bound for the odd binary Euler product

Only finite products are used: the tail has total mass at most `1/6`.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary

/-- The elementary finite product bound for numbers between zero and one. -/
theorem finite_one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h0 := ha0 i (mem_insert_self _ _)
    have h1 := ha1 i (mem_insert_self _ _)
    have hs0 : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha0 j (mem_insert_of_mem hj)
    have hs1 : ∀ j ∈ s, a j ≤ 1 := fun j hj => ha1 j (mem_insert_of_mem hj)
    have hs := sum_nonneg hs0
    rw [sum_insert hi, prod_insert hi]
    calc
      1 - (a i + ∑ j ∈ s, a j) ≤ (1 - a i) * (1 - ∑ j ∈ s, a j) := by nlinarith
      _ ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) :=
        mul_le_mul_of_nonneg_left (ih hs0 hs1) (by linarith)

/-- Any finite selection of odd binary powers after the first has sum at most `1/6`. -/
theorem odd_binary_tail_sum_le (s : Finset ℕ)
    (hodd : ∀ d ∈ s, Odd d) (hlarge : ∀ d ∈ s, 3 ≤ d) :
    (∑ d ∈ s, (1 / 2 : ℝ) ^ d) ≤ 1 / 6 := by
  let N := s.sup id + 1
  have hsub : s ⊆ (range N).image (fun i => 2 * i + 3) := by
    intro d hd
    obtain ⟨k, hk⟩ := hodd d hd
    have h3 := hlarge d hd
    have hkpos : 0 < k := by omega
    refine mem_image.mpr ⟨k - 1, mem_range.mpr ?_, ?_⟩
    · have hds : d ≤ s.sup id := le_sup (f := id) hd
      dsimp [N]
      omega
    · omega
  have hs := sum_le_sum_of_subset_of_nonneg hsub
    (fun d _ _ => by positivity : ∀ d ∈ (range N).image (fun i => 2 * i + 3),
      d ∉ s → 0 ≤ (1 / 2 : ℝ) ^ d)
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 3) := by
    intro i j h
    change 2 * i + 3 = 2 * j + 3 at h
    omega
  rw [sum_image (fun _ _ _ _ h => hinj h)] at hs
  have he (i : ℕ) : (1 / 2 : ℝ) ^ (2 * i + 3) = (1 / 8) * (1 / 4) ^ i := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  simp_rw [he] at hs
  rw [← mul_sum] at hs
  have hg : (∑ i ∈ range N, (1 / 4 : ℝ) ^ i) ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hp : (0 : ℝ) ≤ (1 / 4) ^ N := by positivity
    norm_num
    nlinarith
  linarith

/-- The corrected completion's constant `5/12`, for every finite odd positive index set. -/
theorem odd_binary_product_lower (s : Finset ℕ)
    (hodd : ∀ d ∈ s, Odd d) (hpos : ∀ d ∈ s, 0 < d) :
    (5 : ℝ) / 12 ≤ ∏ d ∈ s, (1 - (1 / 2 : ℝ) ^ d) := by
  have htail : (5 : ℝ) / 6 ≤ ∏ d ∈ s.erase 1, (1 - (1 / 2 : ℝ) ^ d) := by
    have ht := odd_binary_tail_sum_le (s.erase 1)
      (fun d hd => hodd d (mem_of_mem_erase hd)) (fun d hd => by
        have hne := ne_of_mem_erase hd
        have hp := hpos d (mem_of_mem_erase hd)
        obtain ⟨k, hk⟩ := hodd d (mem_of_mem_erase hd)
        omega)
    have hprod := finite_one_sub_sum_le_prod (s.erase 1) (fun d => (1 / 2 : ℝ) ^ d)
      (fun _ _ => by positivity) (fun d _ => pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  by_cases h1 : 1 ∈ s
  · rw [← prod_erase_mul _ _ h1]
    norm_num
    nlinarith
  · simpa only [erase_eq_of_notMem h1] using
      le_trans (by norm_num : (5 : ℝ) / 12 ≤ 5 / 6) htail

end LambertDigits.NumberFields.Binary
#print axioms LambertDigits.NumberFields.Binary.odd_binary_product_lower
