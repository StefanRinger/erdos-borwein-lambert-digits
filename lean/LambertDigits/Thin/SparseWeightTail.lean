import LambertDigits.Thin.SparseWeightedSums

/-! # The weighted support tail in the first summation term of Lemma
-/

noncomputable section
open Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

theorem sparse_weight_square_sum_le (S : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {b : ℝ} (hb : 1 ≤ b) (z : ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ∈ S ∧ b ≤ (a : ℝ)) :
    (∑ a ∈ A, (smallPrimeWeight z a) ^ 2 / (a : ℝ)) ≤
      dyadicConstant * C_S * b ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * b)) ^ 2 := by
  have hpoint (a : ℕ) (ha : a ∈ A) :
      (smallPrimeWeight z a) ^ 2 / (a : ℝ) ≤
        (Real.logb 2 (4 * (a : ℝ))) ^ 2 / (a : ℝ) := by
    have ha1 : 1 ≤ a := by exact_mod_cast hb.trans (hA a ha).2
    have hψ : 0 ≤ smallPrimeWeight z a := zero_le_one.trans (one_le_smallPrimeWeight _ _)
    have hψlog := smallPrimeWeight_le_log (z := z) ha1
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg a)
    gcongr
  have hdyad := dyadic_finite_sum_le S C_S hC_S hcount hb (by norm_num : (1 : ℝ) ≤ 1) A hA
  simp only [mul_one] at hdyad
  exact (Finset.sum_le_sum hpoint).trans hdyad

theorem sparse_weight_square_tsum_le (S R : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {b : ℝ} (hb : 1 ≤ b) (z : ℕ) (hRS : R ⊆ S)
    (hbR : ∀ a ∈ R, b ≤ (a : ℝ)) :
    Summable (fun a : ℕ => if a ∈ R then (smallPrimeWeight z a) ^ 2 / (a : ℝ) else 0) ∧
    (∑' a : ℕ, if a ∈ R then (smallPrimeWeight z a) ^ 2 / (a : ℝ) else 0) ≤
      dyadicConstant * C_S * b ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * b)) ^ 2 := by
  let f : ℕ → ℝ := fun a => if a ∈ R then (smallPrimeWeight z a) ^ 2 / (a : ℝ) else 0
  have hf : 0 ≤ f := by intro a; dsimp [f]; split_ifs <;> positivity
  have hfinite (A : Finset ℕ) : (∑ a ∈ A, f a) ≤
      dyadicConstant * C_S * b ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * b)) ^ 2 := by
    have hh := sparse_weight_square_sum_le S C_S hC_S hcount hb z (A.filter (· ∈ R))
      (fun a ha => ⟨hRS (Finset.mem_filter.mp ha).2, hbR a (Finset.mem_filter.mp ha).2⟩)
    simpa only [Finset.sum_filter, f] using hh
  exact ⟨summable_of_sum_le hf hfinite, Real.tsum_le_of_sum_le hf hfinite⟩

end LambertDigits.Thin
