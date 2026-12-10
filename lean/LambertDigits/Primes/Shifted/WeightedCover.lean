import LambertDigits.Primes.Shifted.LogShells

/-! # Weighted counting by a countable finite-set cover -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: a finite nonnegative sum is bounded by the sums over any countable cover.
-/
theorem sum_le_tsum_of_cover {α : Type*} [DecidableEq α] (s : Finset α)
    (E : ℕ → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hcover : ∀ a ∈ s, ∃ i, a ∈ E i)
    (hE : Summable (fun i => ∑ a ∈ E i, f a)) :
    (∑ a ∈ s, f a) ≤ ∑' i : ℕ, ∑ a ∈ E i, f a := by
  let k : α → ℕ := fun a => if ha : a ∈ s then Nat.find (hcover a ha) else 0
  let J : Finset ℕ := s.image k
  have hk (a : α) (ha : a ∈ s) : a ∈ E (k a) := by
    simp only [k, dif_pos ha]
    exact Nat.find_spec (hcover a ha)
  have hpoint (a : α) (ha : a ∈ s) : f a ≤ ∑ i ∈ J, if a ∈ E i then f a else 0 := by
    have h := single_le_sum (s := J) (a := k a) (f := fun i => if a ∈ E i then f a else 0)
      (fun i hi => by split_ifs <;> positivity [hf a]) (mem_image.mpr ⟨a, ha, rfl⟩)
    simpa only [if_pos (hk a ha)] using h
  have hh := sum_le_sum hpoint
  rw [sum_comm] at hh
  have hinner (i : ℕ) (hi : i ∈ J) :
      (∑ a ∈ s, if a ∈ E i then f a else 0) ≤ ∑ a ∈ E i, f a := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
      (fun a ha ha' => hf a)
  exact (hh.trans (sum_le_sum hinner)).trans
    (hE.sum_le_tsum J (fun i hi => sum_nonneg fun a ha => hf a))

/-- `lem:ew`: a logarithmic shell cover with a power bound is summable.
-/
theorem sum_le_log_shell_cover {α : Type*} [DecidableEq α] (s : Finset α)
    (E : ℕ → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hcover : ∀ a ∈ s, ∃ i, a ∈ E i)
    {Y : ℕ} (hY : 2 ≤ Y) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A)
    (hbound : ∀ i, (∑ a ∈ E i, f a) ≤ A * (Real.log (logShell Y i : ℝ)) ^ (-δ)) :
    (∑ a ∈ s, f a) ≤
      (A / (1 - (2 : ℝ) ^ (-δ))) * (Real.log (Y : ℝ)) ^ (-δ) := by
  let r : ℝ := (2 : ℝ) ^ (-δ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs : HasSum (fun i : ℕ => A * (Real.log (Y : ℝ)) ^ (-δ) * r ^ i)
      (A * (Real.log (Y : ℝ)) ^ (-δ) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hb (i : ℕ) : (∑ a ∈ E i, f a) ≤
      A * (Real.log (Y : ℝ)) ^ (-δ) * r ^ i := by
    have hh := hbound i
    rw [logShell_rpow hY i δ] at hh
    simpa only [r, mul_assoc] using hh
  have hE : Summable (fun i => ∑ a ∈ E i, f a) :=
    Summable.of_nonneg_of_le (fun i => sum_nonneg fun a ha => hf a) hb hs.summable
  have hh := (sum_le_tsum_of_cover s E f hf hcover hE).trans
    (hE.tsum_le_tsum hb hs.summable)
  rw [hs.tsum_eq] at hh
  convert hh using 1 <;> simp only [r, div_eq_mul_inv] <;> ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.sum_le_tsum_of_cover

#print axioms LambertDigits.Primes.Shifted.sum_le_log_shell_cover
