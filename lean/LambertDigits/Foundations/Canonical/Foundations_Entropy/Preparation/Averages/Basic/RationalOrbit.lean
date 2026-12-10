import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.Irrationality
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Codes

/-! # Rational sub-window entropy bounds

A rational orbit has at most its denominator many distinct word codes of any
fixed length. Subadditivity bounds the entropy of an arbitrary `T`-coordinate
sub-window vector by `T log₂ Q`. This already contradicts the lower bound of
Proposition as the word length grows, without identifying a common period
of the sub-window indices.
-/

open Finset Real

namespace LambertDigits.Averages

/-- Any sampling of a rational orbit has word entropy at most its denominator's
logarithm, uniformly over the sampled indices and the word length. -/
theorem Sample.H_wordCode_comp_le_of_rational {ι : Type*} (S : Sample ι)
    {B Q : ℕ} (hQ : 0 < Q) {α : ℝ} (hα : ∃ z : ℤ, (Q : ℝ) * α = z)
    (m : ι → ℕ) (R : ℕ) :
    S.H (fun i => wordCode B R ((B : ℝ) ^ m i * α)) ≤ logb 2 Q := by
  classical
  have hrep : ∀ n : ℕ, ∃ r : Fin Q,
      wordCode B R ((B : ℝ) ^ n * α) = wordCode B R ((r : ℝ) / Q) := by
    intro n
    obtain ⟨r, hr, h⟩ := digits_rational_eq (B := B) hQ hα 0 n
    refine ⟨⟨r, hr⟩, wordCode_eq_of_digit_eq B R _ _ ?_⟩
    intro j _
    simpa using h j
  choose c hc using hrep
  refine (S.H_le_of_determined _ (fun i => c (m i)) ?_).trans ?_
  · intro i _ j _ hij
    rw [hc (m j), hc (m i), hij]
  · simpa using S.H_le_logb_card (fun i => c (m i)) univ (fun _ _ => mem_univ _)

/-- A base-`B^R` grid code is exactly the vector of length-`R` base-`B` word codes. -/
theorem gridCode_pow_eq_wordCode {T : ℕ} (B R : ℕ) (x : Fin T → ℝ) :
    gridCode (B ^ R) x = fun j => wordCode B R (x j) := by
  funext j
  simp only [gridCode, digit, wordCode, Nat.cast_pow]

/-- Every rational sub-window vector has entropy at most `T log₂ Q`, without
any restriction on the index maps (irrationality consequence of Proposition).
-/
theorem Sample.H_rational_orbit_gridCode_le {ι : Type*} (S : Sample ι)
    {B Q T : ℕ} (hQ : 0 < Q) {α : ℝ} (hα : ∃ z : ℤ, (Q : ℝ) * α = z)
    (m : ι → Fin T → ℕ) (R : ℕ) :
    S.H (fun i => gridCode (B ^ R) (fun j => (B : ℝ) ^ m i j * α)) ≤
      (T : ℝ) * logb 2 Q := by
  simp only [gridCode_pow_eq_wordCode]
  have hpi := S.H_pi_le_sum (fun i j => wordCode B R ((B : ℝ) ^ m i j * α))
  rw [← sum_mul] at hpi
  refine (le_of_mul_le_mul_right hpi log_two_pos').trans ?_
  calc (∑ j : Fin T, S.H (fun i => wordCode B R ((B : ℝ) ^ m i j * α)))
      ≤ ∑ _j : Fin T, logb 2 (Q : ℝ) :=
        sum_le_sum fun j _ => S.H_wordCode_comp_le_of_rational hQ hα (fun i => m i j) R
    _ = (T : ℝ) * logb 2 Q := by simp

end LambertDigits.Averages
