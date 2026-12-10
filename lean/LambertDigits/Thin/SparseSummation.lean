import LambertDigits.Thin.SparseSummationsDefinitions
import LambertDigits.Thin.SparseWeightTail

/-! # Finite summation of the four single-element bounds -/

noncomputable section
open Finset
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Thin

def sparseSigmaOne (A : Finset ℕ) (b z : ℕ) : ℝ :=
  ∑ a ∈ A.erase b, if IsZRough z (a / Nat.gcd a b) then
    1 / ((a / Nat.gcd a b : ℕ) : ℝ) else 0

def sparseSigmaTwo (A : Finset ℕ) (b M z : ℕ) : ℝ :=
  ∑ a ∈ A, if IsZRough z (a / Nat.gcd a M) then
    (Nat.gcd (Nat.gcd a b) M : ℝ) * smallPrimeWeight z a / a else 0

theorem sparse_window_dvd_weight_sum_le (L₁ L₂ a d : ℕ) (hd : 0 < d)
    (v : ℝ) (hv : 0 ≤ v) :
    (∑ i ∈ sparseWindowOffsets L₁ L₂,
      (if (d : ℤ) ∣ i then (1 : ℝ) else 0) * (d : ℝ) * v / a) ≤
      ((L₁ : ℝ) + L₂) * v / a := by
  let W := sparseWindowOffsets L₁ L₂
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcount : ((W.filter fun i => (d : ℤ) ∣ i).card : ℝ) ≤
      ((L₁ : ℝ) + L₂) / d := by
    simpa only [W, sparseWindowOffsets, Finset.filter_filter] using window_multiples_card_le L₁ L₂ d
  have hcount' := (le_div_iff₀ hdR).mp hcount
  have he (i : ℤ) : (if (d : ℤ) ∣ i then (1 : ℝ) else 0) * (d : ℝ) * v / a =
      if (d : ℤ) ∣ i then (d : ℝ) * v / a else 0 := by
    split_ifs <;> simp
  calc
    _ = ((W.filter fun i => (d : ℤ) ∣ i).card : ℝ) * ((d : ℝ) * v / a) := by
      simp_rw [he]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, W]
    _ = (((W.filter fun i => (d : ℤ) ∣ i).card : ℝ) * d) * (v / a) := by ring
    _ ≤ ((L₁ : ℝ) + L₂) * (v / a) :=
      mul_le_mul_of_nonneg_right hcount' (div_nonneg hv (Nat.cast_nonneg _))
    _ = _ := by ring

theorem sparse_first_shift_sum_le {a : ℕ} (ha : 0 < a) (b z T X L₁ L₂ : ℕ) :
    (∑ i ∈ sparseWindowOffsets L₁ L₂, sparseFirstShiftBound a b z T X i) ≤
      ((L₁ : ℝ) + L₂) * (smallPrimeWeight z a) ^ 2 / a + ((L₁ : ℝ) + L₂) / T := by
  have hψ1 := one_le_smallPrimeWeight z a
  have hψ0 : 0 ≤ smallPrimeWeight z a := zero_le_one.trans hψ1
  have hψsq : smallPrimeWeight z a ≤ (smallPrimeWeight z a) ^ 2 := by nlinarith
  have hmain := sparse_window_dvd_weight_sum_le L₁ L₂ a (Nat.gcd a b)
    (Nat.gcd_pos_of_pos_left b ha) (smallPrimeWeight z a) hψ0
  have herr : (∑ _i ∈ sparseWindowOffsets L₁ L₂, if a ≤ X then (1 : ℝ) / T else 0) ≤
      ((L₁ : ℝ) + L₂) / T := by
    calc
      _ ≤ ∑ _i ∈ sparseWindowOffsets L₁ L₂, (1 : ℝ) / T := by
        apply Finset.sum_le_sum
        intro i hi
        split_ifs <;> first | exact le_rfl | positivity
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, sparseWindowOffsets_card, Nat.cast_add]
        ring
  unfold sparseFirstShiftBound
  rw [Finset.sum_add_distrib]
  exact add_le_add (hmain.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hψsq (by positivity)) (Nat.cast_nonneg _))) herr

theorem sparse_second_shift_sum_le {a : ℕ} (ha : 0 < a) (b M z T X L₁ L₂ : ℕ) :
    (∑ i ∈ sparseWindowOffsets L₁ L₂, sparseSecondShiftBound a b M z T X i) ≤
      ((L₁ : ℝ) + L₂) * (smallPrimeWeight z a) ^ 2 / a + ((L₁ : ℝ) + L₂) / T := by
  have hmain := sparse_window_dvd_weight_sum_le L₁ L₂ a (Nat.gcd (Nat.gcd a b) M)
    (Nat.gcd_pos_of_pos_left M (Nat.gcd_pos_of_pos_left b ha))
    ((smallPrimeWeight z a) ^ 2) (sq_nonneg _)
  have herr : (∑ _i ∈ sparseWindowOffsets L₁ L₂, if a ≤ 2 * X then (1 : ℝ) / T else 0) ≤
      ((L₁ : ℝ) + L₂) / T := by
    calc
      _ ≤ ∑ _i ∈ sparseWindowOffsets L₁ L₂, (1 : ℝ) / T := by
        apply Finset.sum_le_sum
        intro i hi
        split_ifs <;> first | exact le_rfl | positivity
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, sparseWindowOffsets_card, Nat.cast_add]
        ring
  unfold sparseSecondShiftBound
  rw [Finset.sum_add_distrib]
  exact add_le_add hmain herr

theorem sparse_first_center_bound_le (a b z T X : ℕ) :
    sparseFirstCenterBound a b z T X ≤
      (if IsZRough z (a / Nat.gcd a b) then 1 / ((a / Nat.gcd a b : ℕ) : ℝ) else 0) + 1 / T := by
  have hT0 : (0 : ℝ) ≤ 1 / T := by positivity
  unfold sparseFirstCenterBound
  split_ifs <;> simp_all <;> linarith

theorem sparse_second_center_bound_le (a b M z T X : ℕ) :
    sparseSecondCenterBound a b M z T X ≤
      (if IsZRough z (a / Nat.gcd a M) then
        (Nat.gcd (Nat.gcd a b) M : ℝ) * smallPrimeWeight z a / a else 0) + 1 / T := by
  have hT0 : (0 : ℝ) ≤ 1 / T := by positivity
  unfold sparseSecondCenterBound
  split_ifs <;> simp_all <;> linarith

/-- The paper's summation inequality first in its stronger finite
form, with endpoint error exactly (2L+2)|A|/T. -/
theorem sparseRhsSum_le_finite (A : Finset ℕ) (b M z T X L₁ L₂ : ℕ)
    (hA : ∀ a ∈ A, 0 < a) :
    sparseRhsSum A b M z T X L₁ L₂ ≤
      2 * ((L₁ : ℝ) + L₂) * (∑ a ∈ A, (smallPrimeWeight z a) ^ 2 / a) +
      sparseSigmaOne A b z + sparseSigmaTwo A b M z +
      (2 * ((L₁ : ℝ) + L₂) + 2) * A.card / T := by
  let L : ℝ := (L₁ : ℝ) + L₂
  let F : ℝ := ∑ a ∈ A, (smallPrimeWeight z a) ^ 2 / a
  have hshift1 : (∑ a ∈ A, ∑ i ∈ sparseWindowOffsets L₁ L₂,
      sparseFirstShiftBound a b z T X i) ≤ L * F + L * A.card / T := by
    calc
      _ ≤ ∑ a ∈ A, (L * (smallPrimeWeight z a) ^ 2 / a + L / T) :=
        Finset.sum_le_sum (fun a ha => sparse_first_shift_sum_le (hA a ha) b z T X L₁ L₂)
      _ = _ := by
        simp only [Finset.sum_add_distrib, mul_div_assoc, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, F]
        ring
  have hshift2 : (∑ a ∈ A, ∑ i ∈ sparseWindowOffsets L₁ L₂,
      sparseSecondShiftBound a b M z T X i) ≤ L * F + L * A.card / T := by
    calc
      _ ≤ ∑ a ∈ A, (L * (smallPrimeWeight z a) ^ 2 / a + L / T) :=
        Finset.sum_le_sum (fun a ha => sparse_second_shift_sum_le (hA a ha) b M z T X L₁ L₂)
      _ = _ := by
        simp only [Finset.sum_add_distrib, mul_div_assoc, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, F]
        ring
  have hcenter1 : (∑ a ∈ A.erase b, sparseFirstCenterBound a b z T X) ≤
      sparseSigmaOne A b z + (A.card : ℝ) / T := by
    calc
      _ ≤ ∑ a ∈ A.erase b,
          ((if IsZRough z (a / Nat.gcd a b) then 1 / ((a / Nat.gcd a b : ℕ) : ℝ) else 0) + 1 / T) :=
        Finset.sum_le_sum (fun a _ => sparse_first_center_bound_le a b z T X)
      _ = sparseSigmaOne A b z + ((A.erase b).card : ℝ) / T := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        dsimp [sparseSigmaOne]
        ring
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset b A))) (Nat.cast_nonneg _))
  have hcenter2 : (∑ a ∈ A, sparseSecondCenterBound a b M z T X) ≤
      sparseSigmaTwo A b M z + (A.card : ℝ) / T := by
    calc
      _ ≤ ∑ a ∈ A,
          ((if IsZRough z (a / Nat.gcd a M) then
            (Nat.gcd (Nat.gcd a b) M : ℝ) * smallPrimeWeight z a / a else 0) + 1 / T) :=
        Finset.sum_le_sum (fun a _ => sparse_second_center_bound_le a b M z T X)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        dsimp [sparseSigmaTwo]
        ring
  unfold sparseRhsSum
  rw [Finset.sum_add_distrib]
  calc
    _ ≤ (L * F + L * A.card / T) + (sparseSigmaOne A b z + (A.card : ℝ) / T) +
        ((sparseSigmaTwo A b M z + (A.card : ℝ) / T) + (L * F + L * A.card / T)) :=
      add_le_add (add_le_add hshift1 hcenter1) (add_le_add hcenter2 hshift2)
    _ = _ := by dsimp [L, F]; ring

end LambertDigits.Thin
