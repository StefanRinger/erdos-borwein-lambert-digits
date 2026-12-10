import LambertDigits.Correlation.Natural.Definitions

/-!
# Finite algebra for the narrow frequency boundary

These elementary identities contain neither a correlation theorem nor
an additional analytic assumption. They are the small initial components
for frequency extrapolation.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Correlation.Natural

/-- The exact finite extrapolation identity. The original value is
reconstructed from `k` shifted values and a remainder of order `k`. -/
theorem binomial_interpolation (k : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range k,
      (-1 : ℂ) ^ j * (k.choose (j + 1) : ℂ) * z ^ (j + 1)) +
        (1 - z) ^ k = 1 := by
  have hb := add_pow (-z) (1 : ℂ) k
  rw [Finset.sum_range_succ'] at hb
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at hb
  have hs : (∑ j ∈ Finset.range k, (-z) ^ (j + 1) * (k.choose (j + 1) : ℂ)) =
      -(∑ j ∈ Finset.range k,
        (-1 : ℂ) ^ j * (k.choose (j + 1) : ℂ) * z ^ (j + 1)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [neg_pow, pow_succ (-1 : ℂ)]
    ring
  rw [hs, show -z + 1 = 1 - z by ring] at hb
  rw [hb]
  ring

/-- Interpolation coefficients have total absolute value at most `2^k`.
The bound is independent of frequency, functions and scale. -/
theorem sum_interpolation_coeff_norm_le (k : ℕ) :
    (∑ j ∈ Finset.range k, ‖(-1 : ℂ) ^ j * (k.choose (j + 1) : ℂ)‖) ≤
      (2 : ℝ) ^ k := by
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  have hb := Nat.sum_range_choose k
  rw [Finset.sum_range_succ'] at hb
  simp only [Nat.choose_zero_right] at hb
  have hn : (∑ j ∈ Finset.range k, k.choose (j + 1)) ≤ 2 ^ k := by omega
  exact_mod_cast hn

/-- If the phase lies in the small missing strip, it can be shifted in
one direction away from the nearby integer. All finitely many new phases
reach the larger threshold; other integers remain far away. -/
theorem distance_outward {δ₀ δ s ϑ : ℝ} (K : ℕ)
    (hs : 0 ≤ s) (hbuffer : δ ≤ δ₀ + s)
    (hsmall : 2 * δ + (K : ℝ) * s ≤ 1)
    (hgap : LambertDigits.Correlation.Interface.DistanceAtLeast δ₀ ϑ)
    (hnot : ¬ LambertDigits.Correlation.Interface.DistanceAtLeast δ ϑ) :
    ∃ t : ℝ, |t| = s ∧ ∀ j : ℕ, j < K →
      LambertDigits.Correlation.Interface.DistanceAtLeast δ (ϑ + ((j + 1 : ℕ) : ℝ) * t) := by
  change ¬ ∀ m : ℤ, δ ≤ |ϑ - (m : ℝ)| at hnot
  push_neg at hnot
  obtain ⟨m, hm⟩ := hnot
  have hmlo := hgap m
  by_cases hside : 0 ≤ ϑ - (m : ℝ)
  · rw [abs_of_nonneg hside] at hm hmlo
    refine ⟨s, abs_of_nonneg hs, ?_⟩
    intro j hj n
    have hjlo : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j))
    have hjhi : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
    have htlo : s ≤ ((j + 1 : ℕ) : ℝ) * s := by nlinarith
    have hthi : ((j + 1 : ℕ) : ℝ) * s ≤ (K : ℝ) * s :=
      mul_le_mul_of_nonneg_right hjhi hs
    by_cases hnm : n ≤ m
    · have hnr : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      have hp : δ ≤ ϑ + ((j + 1 : ℕ) : ℝ) * s - (n : ℝ) := by linarith
      exact hp.trans (le_abs_self _)
    · have hmn : m + 1 ≤ n := by omega
      have hnr : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
      have hp : δ ≤ -(ϑ + ((j + 1 : ℕ) : ℝ) * s - (n : ℝ)) := by linarith
      exact hp.trans (neg_le_abs _)
  · have hside' : ϑ - (m : ℝ) ≤ 0 := le_of_not_ge hside
    rw [abs_of_nonpos hside'] at hm hmlo
    refine ⟨-s, by simpa only [abs_neg] using abs_of_nonneg hs, ?_⟩
    intro j hj n
    have hjlo : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j))
    have hjhi : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
    have htlo : s ≤ ((j + 1 : ℕ) : ℝ) * s := by nlinarith
    have hthi : ((j + 1 : ℕ) : ℝ) * s ≤ (K : ℝ) * s :=
      mul_le_mul_of_nonneg_right hjhi hs
    by_cases hmn : m ≤ n
    · have hnr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hp : δ ≤ -(ϑ + ((j + 1 : ℕ) : ℝ) * (-s) - (n : ℝ)) := by linarith
      exact hp.trans (neg_le_abs _)
    · have hnm : n + 1 ≤ m := by omega
      have hnr : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
      have hp : δ ≤ ϑ + ((j + 1 : ℕ) : ℝ) * (-s) - (n : ℝ) := by linarith
      exact hp.trans (le_abs_self _)

#print axioms binomial_interpolation
#print axioms sum_interpolation_coeff_norm_le
#print axioms distance_outward

end LambertDigits.Correlation.Natural
