import LambertDigits.Thin.SparseSums
import LambertDigits.Thin.Weights

/-! # The two weighted quotient sums in Lemma
-/

noncomputable section
open Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

theorem quotient_logweight_ge_one {b w : ℕ} (hb : 1 ≤ b) (hw : 1 ≤ w) :
    1 ≤ Real.logb 2 (4 * (b : ℝ) * (w : ℝ)) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hbw : (1 : ℝ) ≤ (b : ℝ) * w := by nlinarith
  calc
    1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by nlinarith)

theorem one_div_le_quotient_logweight {b w : ℕ} (hb : 1 ≤ b) (hw : 1 ≤ w) :
    1 / (w : ℝ) ≤ (Real.logb 2 (4 * (b : ℝ) * (w : ℝ))) ^ 2 / (w : ℝ) := by
  have hlog := quotient_logweight_ge_one hb hw
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg w)
  nlinarith

/-- Each Σ₂ summand is bounded by the same quotient majorant as
the corresponding Σ₁ summand. -/
theorem sparse_weight_le_quotient_logweight {z b a d : ℕ}
    (hb : 1 ≤ b) (hdb : d ∣ b) (hda : d ∣ a) (hw : 1 ≤ a / d) :
    (d : ℝ) * smallPrimeWeight z a / (a : ℝ) ≤
      (Real.logb 2 (4 * (b : ℝ) * ((a / d : ℕ) : ℝ))) ^ 2 /
        ((a / d : ℕ) : ℝ) := by
  have hd : 1 ≤ d := Nat.pos_of_dvd_of_pos hdb hb
  have hdeq : d * (a / d) = a := Nat.mul_div_cancel' hda
  have ha : 1 ≤ a := by rw [← hdeq]; exact Nat.mul_pos hd hw
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hwR : 0 < ((a / d : ℕ) : ℝ) := by exact_mod_cast hw
  have haeqR : (a : ℝ) = (d : ℝ) * ((a / d : ℕ) : ℝ) := by
    exact_mod_cast hdeq.symm
  have habw : (a : ℝ) ≤ (b : ℝ) * ((a / d : ℕ) : ℝ) := by
    rw [haeqR]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hb hdb)) hwR.le
  have hweight : smallPrimeWeight z a ≤
      Real.logb 2 (4 * (b : ℝ) * ((a / d : ℕ) : ℝ)) := by
    refine (smallPrimeWeight_le_log ha).trans ?_
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    nlinarith
  have hlog := quotient_logweight_ge_one hb hw
  have hsq : smallPrimeWeight z a ≤
      (Real.logb 2 (4 * (b : ℝ) * ((a / d : ℕ) : ℝ))) ^ 2 := by
    nlinarith
  calc
    (d : ℝ) * smallPrimeWeight z a / (a : ℝ) =
        smallPrimeWeight z a / ((a / d : ℕ) : ℝ) := by
      rw [haeqR]
      exact mul_div_mul_left _ _ hdR.ne'
    _ ≤ _ := div_le_div_of_nonneg_right hsq hwR.le

/-- The finite version of the first quotient sum Σ₁. -/
theorem sparse_reciprocal_sum_le (S : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {b : ℕ} (hb : 1 ≤ b) {y : ℝ} (hy : 1 ≤ y)
    (A : Finset ℕ) (D : ℕ → ℕ)
    (hA : ∀ a ∈ A, a ∈ S) (hDb : ∀ a ∈ A, D a ∣ b)
    (hDa : ∀ a ∈ A, D a ∣ a)
    (hyA : ∀ a ∈ A, y ≤ ((a / D a : ℕ) : ℝ)) :
    (∑ a ∈ A, 1 / ((a / D a : ℕ) : ℝ)) ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * y ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * y)) ^ 2 := by
  refine (Finset.sum_le_sum (fun a ha => ?_)).trans
    (sparse_quotient_sum_le S C_S hC_S hcount hb hy A D hA hDb hDa hyA)
  exact one_div_le_quotient_logweight hb (by exact_mod_cast hy.trans (hyA a ha))

/-- The finite version of the second quotient sum Σ₂. -/
theorem sparse_weighted_sum_le (S : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {b : ℕ} (hb : 1 ≤ b) {y : ℝ} (hy : 1 ≤ y) (z : ℕ)
    (A : Finset ℕ) (D : ℕ → ℕ)
    (hA : ∀ a ∈ A, a ∈ S) (hDb : ∀ a ∈ A, D a ∣ b)
    (hDa : ∀ a ∈ A, D a ∣ a)
    (hyA : ∀ a ∈ A, y ≤ ((a / D a : ℕ) : ℝ)) :
    (∑ a ∈ A, (D a : ℝ) * smallPrimeWeight z a / (a : ℝ)) ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * y ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * y)) ^ 2 := by
  refine (Finset.sum_le_sum (fun a ha => ?_)).trans
    (sparse_quotient_sum_le S C_S hC_S hcount hb hy A D hA hDb hDa hyA)
  exact sparse_weight_le_quotient_logweight hb (hDb a ha) (hDa a ha)
    (by exact_mod_cast hy.trans (hyA a ha))

/-- The infinite version of the first quotient sum, with summability. -/
theorem sparse_reciprocal_tsum_le (S R : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {b : ℕ} (hb : 1 ≤ b) {y : ℝ} (hy : 1 ≤ y) (D : ℕ → ℕ)
    (hRS : R ⊆ S) (hDb : ∀ a ∈ R, D a ∣ b)
    (hDa : ∀ a ∈ R, D a ∣ a)
    (hyR : ∀ a ∈ R, y ≤ ((a / D a : ℕ) : ℝ)) :
    Summable (fun a : ℕ => if a ∈ R then 1 / ((a / D a : ℕ) : ℝ) else 0) ∧
    (∑' a : ℕ, if a ∈ R then 1 / ((a / D a : ℕ) : ℝ) else 0) ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * y ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * y)) ^ 2 := by
  let f : ℕ → ℝ := fun a => if a ∈ R then 1 / ((a / D a : ℕ) : ℝ) else 0
  have hf : 0 ≤ f := by intro a; dsimp [f]; split_ifs <;> positivity
  have hfinite (A : Finset ℕ) : (∑ a ∈ A, f a) ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * y ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * y)) ^ 2 := by
    have hh := sparse_reciprocal_sum_le S C_S hC_S hcount hb hy (A.filter (· ∈ R)) D
      (fun a ha => hRS (Finset.mem_filter.mp ha).2)
      (fun a ha => hDb a (Finset.mem_filter.mp ha).2)
      (fun a ha => hDa a (Finset.mem_filter.mp ha).2)
      (fun a ha => hyR a (Finset.mem_filter.mp ha).2)
    simpa only [Finset.sum_filter, f] using hh
  exact ⟨summable_of_sum_le hf hfinite, Real.tsum_le_of_sum_le hf hfinite⟩

/-- The infinite version of the second quotient sum, with summability. -/
theorem sparse_weighted_tsum_le (S R : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {b : ℕ} (hb : 1 ≤ b) {y : ℝ} (hy : 1 ≤ y) (z : ℕ) (D : ℕ → ℕ)
    (hRS : R ⊆ S) (hDb : ∀ a ∈ R, D a ∣ b)
    (hDa : ∀ a ∈ R, D a ∣ a)
    (hyR : ∀ a ∈ R, y ≤ ((a / D a : ℕ) : ℝ)) :
    Summable (fun a : ℕ => if a ∈ R then (D a : ℝ) * smallPrimeWeight z a / (a : ℝ) else 0) ∧
    (∑' a : ℕ, if a ∈ R then (D a : ℝ) * smallPrimeWeight z a / (a : ℝ) else 0) ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * y ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * y)) ^ 2 := by
  let f : ℕ → ℝ := fun a => if a ∈ R then (D a : ℝ) * smallPrimeWeight z a / (a : ℝ) else 0
  have hf : 0 ≤ f := by
    intro a
    dsimp [f]
    split_ifs
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_smallPrimeWeight _ _)))
        (Nat.cast_nonneg _)
    · exact le_rfl
  have hfinite (A : Finset ℕ) : (∑ a ∈ A, f a) ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * y ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * y)) ^ 2 := by
    have hh := sparse_weighted_sum_le S C_S hC_S hcount hb hy z (A.filter (· ∈ R)) D
      (fun a ha => hRS (Finset.mem_filter.mp ha).2)
      (fun a ha => hDb a (Finset.mem_filter.mp ha).2)
      (fun a ha => hDa a (Finset.mem_filter.mp ha).2)
      (fun a ha => hyR a (Finset.mem_filter.mp ha).2)
    simpa only [Finset.sum_filter, f] using hh
  exact ⟨summable_of_sum_le hf hfinite, Real.tsum_le_of_sum_le hf hfinite⟩

end LambertDigits.Thin
