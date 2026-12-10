import LambertDigits.Foundations.Canonical.Foundations_Entropy.Samples

/-!
# Truncating the actual circle words

An error smaller than one cell permits at most three neighboring codes
per coordinate. The reconstruction estimate below concerns conditional
entropy of the actually coupled codes. It uses no independence between
the truncated sum and its tail.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Foundations.Entropy

/-- The three possible neighbors of a circle code, including wraparound. -/
def threeNeighbors (A c : ℕ) : Finset ℕ :=
  (Icc (-1 : ℤ) 1).image fun e => (((c : ℤ) + e) % (A : ℤ)).toNat

theorem card_three_neighbors_le (A c : ℕ) : (threeNeighbors A c).card ≤ 3 := by
  apply card_image_le.trans
  norm_num

/-- A real shift smaller than one cell changes the unreduced integer
code only by -1, 0 or 1. -/
theorem floor_increment_mem_three {A : ℕ} (x δ : ℝ)
    (hδ : (A : ℝ) * |δ| < 1) :
    LambertDigits.Averages.floorIncrement A x δ ∈ Icc (-1 : ℤ) 1 := by
  have h := (LambertDigits.Averages.abs_floorIncrement_le A x δ).trans_lt
    (by linarith : (A : ℝ) * |δ| + 1 < 2)
  have hlo : (-2 : ℤ) < LambertDigits.Averages.floorIncrement A x δ := by
    exact_mod_cast (abs_lt.mp h).1
  have hhi : LambertDigits.Averages.floorIncrement A x δ < (2 : ℤ) := by
    exact_mod_cast (abs_lt.mp h).2
  exact mem_Icc.mpr (by omega)

/-- The digit read modulo one actually belongs to the three-element set. -/
theorem digit_mem_three_neighbors {A : ℕ} (hA : 0 < A) (x δ : ℝ)
    (hδ : (A : ℝ) * |δ| < 1) :
    LambertDigits.Averages.digit A (x + δ) ∈
      threeNeighbors A (LambertDigits.Averages.digit A x) := by
  have h := congrArg Int.toNat
    (LambertDigits.Averages.digit_add_eq_floorIncrement hA x δ)
  have heq : LambertDigits.Averages.digit A (x + δ) =
      (((LambertDigits.Averages.digit A x : ℤ) +
        LambertDigits.Averages.floorIncrement A x δ) % (A : ℤ)).toNat := by
    simpa only [Int.toNat_natCast] using h
  exact mem_image.mpr
    ⟨_, floor_increment_mem_three x δ hδ, heq.symm⟩

def threeVectorNeighbors {T : ℕ} (A : ℕ) (c : Fin T → ℕ) :
    Finset (Fin T → ℕ) := Fintype.piFinset fun j => threeNeighbors A (c j)

theorem card_three_vector_neighbors_le {T : ℕ} (A : ℕ) (c : Fin T → ℕ) :
    (threeVectorNeighbors A c).card ≤ 3 ^ T := by
  rw [threeVectorNeighbors, Fintype.card_piFinset]
  calc ∏ j : Fin T, (threeNeighbors A (c j)).card ≤ ∏ _j : Fin T, 3 :=
        prod_le_prod' fun j _ => card_three_neighbors_le A (c j)
    _ = 3 ^ T := by simp

theorem grid_code_mem_three_vector_neighbors {T A : ℕ} (hA : 0 < A)
    (X Δ : Fin T → ℝ) (hΔ : ∀ j, (A : ℝ) * |Δ j| < 1) :
    LambertDigits.Averages.gridCode A (fun j => X j + Δ j) ∈
      threeVectorNeighbors A (LambertDigits.Averages.gridCode A X) :=
  Fintype.mem_piFinset.mpr fun j => digit_mem_three_neighbors hA (X j) (Δ j) (hΔ j)

/-- The conditional entropy in bits costs at most `T log₂ 3` when every
coordinate of the actual finite sample is shifted by less than one cell.
The direction reconstructs the truncated word from the true word. -/
theorem truncation_conditional_entropy {ι : Type*}
    (S : LambertDigits.Averages.Sample ι) {T A : ℕ} (hA : 0 < A)
    (X Δ : ι → Fin T → ℝ)
    (hΔ : ∀ i ∈ S.s, ∀ j, (A : ℝ) * |Δ i j| < 1) :
    conditionalEntropyBit (samplesMass S)
      (fun i => LambertDigits.Averages.gridCode A (fun j => X i j + Δ i j))
      (fun i => LambertDigits.Averages.gridCode A (X i)) ≤
        (T : ℝ) * logb 2 3 := by
  let U := fun i => LambertDigits.Averages.gridCode A (fun j => X i j + Δ i j)
  let V := fun i => LambertDigits.Averages.gridCode A (X i)
  have hfib (b : Fin T → ℕ) :
      ((S.s.image fun i => (U i, V i)).filter fun p => p.2 = b).card ≤ 3 ^ T := by
    have hsub : ((S.s.image fun i => (U i, V i)).filter fun p => p.2 = b) ⊆
        threeVectorNeighbors A b ×ˢ {b} := by
      intro p hp
      obtain ⟨himage, heq⟩ := mem_filter.mp hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp himage
      change V i = b at heq
      refine mem_product.mpr ⟨?_, mem_singleton.mpr heq⟩
      have hm := grid_code_mem_three_vector_neighbors hA (X i) (Δ i) (hΔ i hi)
      change U i ∈ threeVectorNeighbors A (V i) at hm
      simpa only [heq] using hm
    exact (card_le_card hsub).trans (by
      rw [card_product, card_singleton, mul_one]
      exact card_three_vector_neighbors_le A b)
  have h := S.H_pair_le U V (3 ^ T) hfib
  have hlog : log ((3 ^ T : ℕ) : ℝ) = (T : ℝ) * log 3 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  rw [hlog] at h
  unfold conditionalEntropyBit
  rw [discrete_entropy_bit_sample, discrete_entropy_bit_sample]
  change S.H (fun i => (U i, V i)) - S.H V ≤ (T : ℝ) * logb 2 3
  rw [logb, ← mul_div_assoc]
  apply (le_div_iff₀ (log_pos one_lt_two)).mpr
  nlinarith

theorem logb_two_three_le_two : logb 2 (3 : ℝ) ≤ 2 := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
  rw [log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  exact (div_le_iff₀ (log_pos one_lt_two)).mpr h

/-- The coarser cost constant `2T` used in the paper. -/
theorem truncation_conditional_entropy_le_two {ι : Type*}
    (S : LambertDigits.Averages.Sample ι) {T A : ℕ} (hA : 0 < A)
    (X Δ : ι → Fin T → ℝ)
    (hΔ : ∀ i ∈ S.s, ∀ j, (A : ℝ) * |Δ i j| < 1) :
    conditionalEntropyBit (samplesMass S)
      (fun i => LambertDigits.Averages.gridCode A (fun j => X i j + Δ i j))
      (fun i => LambertDigits.Averages.gridCode A (X i)) ≤ 2 * T := by
  calc _ ≤ (T : ℝ) * logb 2 3 := truncation_conditional_entropy S hA X Δ hΔ
    _ ≤ (T : ℝ) * 2 := mul_le_mul_of_nonneg_left logb_two_three_le_two (Nat.cast_nonneg T)
    _ = 2 * T := by ring

#print axioms truncation_conditional_entropy
#print axioms truncation_conditional_entropy_le_two

end LambertDigits.Foundations.Entropy
