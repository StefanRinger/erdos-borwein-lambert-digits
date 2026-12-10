import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.Criterion
import Mathlib.NumberTheory.Real.Irrational

/-! # Irrationality from logarithmic normality

The general implication used in Theorems is independent of the positive
normality argument. A rational orbit has at most its denominator many points, so
its word entropy is bounded uniformly in the word length. Logarithmic normality
forces the word entropy to converge to the full alphabet entropy instead.
-/

open Finset Filter Topology Real

namespace LambertDigits.Averages

/-- A rational base-power orbit has at most its denominator many word codes, uniformly
in the word length. This is the irrationality step in Theorem.
-/
theorem Sample.H_wordCode_le_of_rational (S : Sample ℕ) {B Q : ℕ} (hQ : 0 < Q)
    {α : ℝ} (hα : ∃ z : ℤ, (Q : ℝ) * α = z) (R : ℕ) :
    S.H (fun m => wordCode B R ((B : ℝ) ^ m * α)) ≤ logb 2 Q := by
  classical
  have hrep : ∀ m : ℕ, ∃ r : Fin Q,
      wordCode B R ((B : ℝ) ^ m * α) = wordCode B R ((r : ℝ) / Q) := by
    intro m
    obtain ⟨r, hr, h⟩ := digits_rational_eq (B := B) hQ hα 0 m
    refine ⟨⟨r, hr⟩, wordCode_eq_of_digit_eq B R _ _ ?_⟩
    intro j _
    simpa using h j
  choose c hc using hrep
  refine (S.H_le_of_determined _ c ?_).trans ?_
  · intro i _ j _ hji
    rw [hc j, hc i, hji]
  · simpa using S.H_le_logb_card c univ (fun _ _ => mem_univ _)

/-- Rational logarithmic-prefix word entropy is bounded independently of the word length. -/
theorem blockEntropy_prefFreq_le_of_rational {B Q : ℕ} (hB : 0 < B) (hQ : 0 < Q)
    {α : ℝ} (hα : ∃ z : ℤ, (Q : ℝ) * α = z) (R X : ℕ) (hX : 1 ≤ X) :
    blockEntropy B R (prefFreq B R α X) ≤ logb 2 Q := by
  rw [blockEntropy_prefFreq_eq hB R α X hX]
  exact (prefSample X hX).H_wordCode_le_of_rational hQ hα R

/-- Any logarithmically normal number is irrational.
This general implication does not assert the still separate additive-series normality theorem.
-/
theorem IsLogNormal.irrational {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (h : IsLogNormal B α) : Irrational α := by
  rintro ⟨q, rfl⟩
  have hden : ∃ z : ℤ, (q.den : ℝ) * (q : ℝ) = z := by
    refine ⟨q.num, ?_⟩
    rw [Rat.cast_def]
    field_simp
  have hlog : 0 < log B / log 2 :=
    div_pos (log_pos (by exact_mod_cast (by omega : 1 < B))) (log_pos one_lt_two)
  obtain ⟨R, hR⟩ := exists_nat_gt (logb 2 (q.den : ℝ) / (log B / log 2))
  have hlarge : logb 2 (q.den : ℝ) < (R : ℝ) * log B / log 2 := by
    have hh := (div_lt_iff₀ hlog).mp hR
    simpa only [mul_div_assoc] using hh
  have hlim := (tendsto_blockEntropy_of_isLogNormal hB h R).eventually
    (lt_mem_nhds hlarge)
  obtain ⟨X, hX, hlt⟩ := ((eventually_ge_atTop 1).and hlim).exists
  exact (not_lt_of_ge (blockEntropy_prefFreq_le_of_rational
    (by omega : 0 < B) q.den_pos hden R X hX)) hlt

end LambertDigits.Averages
