import LambertDigits.Arithmetic.Model.Mertens

/-!
# The uniform Mertens band upper bound in the sieve proof

There is one fixed lower prime
threshold w₁ such that every band (x,x²] above w₁ has reciprocal
sum at most one. The proof uses exclusively the established
uniform real Mertens window form.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

/-- The fixed threshold is independent of the band index and sieve parameter m. -/
theorem mertens_square_band_threshold :
    ∃ w₁ : ℝ, 2 ≤ w₁ ∧ ∀ x : ℝ, 1 ≤ x → w₁ < x ^ 2 →
      primeWindow x (x ^ 2) ≤ 1 := by
  have hlog : Real.log 2 < 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  obtain ⟨X₀, hX₀, hbound⟩ := mertens_window_threshold ((1 - Real.log 2) / 2)
    (by linarith)
  refine ⟨X₀ ^ 2, by nlinarith, ?_⟩
  intro x hx1 hxx
  have hXx : X₀ ≤ x := by nlinarith
  have hx : 1 < x := by linarith
  have hxx' : x ≤ x ^ 2 := by nlinarith
  have h := hbound x (x ^ 2) hXx hxx'
  have hll : Real.log (Real.log (x ^ 2)) - Real.log (Real.log x) = Real.log 2 := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (Real.log_pos hx))]
    ring
  rw [hll] at h
  have hu := (abs_le.mp h).2
  linarith

/-- Arbitrary finite prime subwindows, including empty bands. -/
theorem mertens_partial_prime_band_threshold :
    ∃ w₁ : ℝ, 2 ≤ w₁ ∧ ∀ (P : Finset ℕ) (x : ℝ), 0 ≤ x →
      (∀ p ∈ P, p.Prime ∧ max w₁ x < (p : ℝ) ∧ (p : ℝ) ≤ x ^ 2) →
        (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 1 := by
  obtain ⟨w₁, hw₁, hband⟩ := mertens_square_band_threshold
  refine ⟨w₁, hw₁, ?_⟩
  intro P x hx0 hP
  by_cases hne : P.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hwx : w₁ < x ^ 2 :=
      ((le_max_left _ _).trans_lt (hP p₀ hp₀).2.1).trans_le (hP p₀ hp₀).2.2
    have hx1 : 1 ≤ x := by nlinarith
    have hsub : P ⊆ (⌊x ^ 2⌋₊).primesLE.filter (fun p : ℕ => x < (p : ℝ)) := by
      intro p hp
      refine mem_filter.mpr ⟨?_, ?_⟩
      · exact Nat.mem_primesLE.mpr
          ⟨(Nat.le_floor_iff (sq_nonneg x)).mpr (hP p hp).2.2, (hP p hp).1⟩
      · exact (le_max_right _ _).trans_lt (hP p hp).2.1
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)).trans
      (hband x hx1 hwx)
  · have hzero : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hzero]

#print axioms mertens_square_band_threshold
#print axioms mertens_partial_prime_band_threshold

end LambertDigits.Arithmetic.Model
