import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ArithmeticSieve

/-! # Theorem's factorial first and second moments from raw patterns

The Vandermonde sum is expanded exactly and every correlation bound is
obtained from `RawExactPatternEstimate`.  The auxiliary rational probability
constant is an algebraic lemma; the marked-tuple argument is a separate layer.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

namespace ArithmeticSieveData

theorem factorial_moment_upper (D : ArithmeticSieveData) (r : ℕ) (ε remainder : ℝ)
    (hε : 0 ≤ ε) (hraw : D.RawExactPatternEstimate r ε remainder) :
    (∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose r : ℝ)) ≤
      (1 + ε) * (D.totalIntensity ^ r / (r.factorial : ℝ)) +
        (D.patternCount r : ℝ) * remainder := by
  have hb := (D.factorial_moment_bounds r ε remainder hraw).2
  have hE := elementarySum_le_pow_div_factorial D.shifts D.intensity
    (fun j _ => D.intensity_nonneg j) r
  have hC := D.collisionWeight_nonneg r
  have hp : 0 ≤ 1 + ε := by linarith
  have hmain := mul_le_mul_of_nonneg_left hE hp
  change _ ≤ (1 + ε) * (elementarySum D.shifts D.intensity r - D.collisionWeight r) +
    (D.patternCount r : ℝ) * remainder at hb
  change (1 + ε) * elementarySum D.shifts D.intensity r ≤
    (1 + ε) * (D.totalIntensity ^ r / (r.factorial : ℝ)) at hmain
  nlinarith

theorem factorial_moment_lower (D : ArithmeticSieveData) (r : ℕ) (ε remainder m : ℝ)
    (hε : ε ≤ 1) (hm : 0 ≤ m) (hatom : ∀ j ∈ D.shifts, D.intensity j ≤ m)
    (hraw : D.RawExactPatternEstimate r ε remainder) :
    (1 - ε) * ((max 0 (D.totalIntensity - r * m)) ^ r / (r.factorial : ℝ) -
        D.collisionWeight r) - (D.patternCount r : ℝ) * remainder ≤
      ∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose r : ℝ) := by
  have hb := (D.factorial_moment_bounds r ε remainder hraw).1
  have hE := elementarySum_lower_posPart D.shifts D.intensity
    (fun j _ => D.intensity_nonneg j) m hm hatom r
  have hp : 0 ≤ 1 - ε := by linarith
  have hmain := mul_le_mul_of_nonneg_left hE hp
  change (1 - ε) * (elementarySum D.shifts D.intensity r - D.collisionWeight r) -
    (D.patternCount r : ℝ) * remainder ≤ _ at hb
  change (1 - ε) * ((max 0 (D.totalIntensity - r * m)) ^ r / (r.factorial : ℝ)) ≤
    (1 - ε) * elementarySum D.shifts D.intensity r at hmain
  nlinarith

theorem binomial_second_moment_expansion (D : ArithmeticSieveData) (M : ℕ) :
    (∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose M : ℝ) ^ 2) =
      ∑ t ∈ range (M + 1), (M.choose t : ℝ) * ((M + t).choose t : ℝ) *
        (∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose (M + t) : ℝ)) := by
  simp_rw [choose_sq_expansion_real, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro n hn
  ring

theorem binomial_second_moment_upper (D : ArithmeticSieveData) (M : ℕ)
    (ε remainder : ℕ → ℝ)
    (hε : ∀ t ∈ range (M + 1), 0 ≤ ε (M + t))
    (hraw : ∀ t ∈ range (M + 1),
      D.RawExactPatternEstimate (M + t) (ε (M + t)) (remainder (M + t))) :
    (∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose M : ℝ) ^ 2) ≤
      ∑ t ∈ range (M + 1), (M.choose t : ℝ) * ((M + t).choose t : ℝ) *
        ((1 + ε (M + t)) * (D.totalIntensity ^ (M + t) / ((M + t).factorial : ℝ)) +
          (D.patternCount (M + t) : ℝ) * remainder (M + t)) := by
  rw [D.binomial_second_moment_expansion]
  apply sum_le_sum
  intro t ht
  exact mul_le_mul_of_nonneg_left
    (D.factorial_moment_upper (M + t) _ _ (hε t ht) (hraw t ht)) (by positivity)

end ArithmeticSieveData

theorem vandermonde_factorial_term (M t : ℕ) (Λ : ℝ) :
    (M.choose t : ℝ) * ((M + t).choose t : ℝ) *
        (Λ ^ (M + t) / ((M + t).factorial : ℝ)) =
      (Λ ^ M / (M.factorial : ℝ)) * ((M.choose t : ℝ) * (Λ ^ t / (t.factorial : ℝ))) := by
  have hn := Nat.choose_mul_factorial_mul_factorial (show t ≤ M + t by omega)
  rw [Nat.add_sub_cancel] at hn
  have hc : ((M + t).choose t : ℝ) * (t.factorial : ℝ) * (M.factorial : ℝ) =
      ((M + t).factorial : ℝ) := by exact_mod_cast hn
  have hM : (M.factorial : ℝ) ≠ 0 := by positivity
  have ht : (t.factorial : ℝ) ≠ 0 := by positivity
  have hMt : ((M + t).factorial : ℝ) ≠ 0 := by positivity
  rw [pow_add]
  field_simp
  convert congrArg (fun x : ℝ => (M.choose t : ℝ) * Λ ^ M * Λ ^ t * x) hc using 1
  ring

theorem vandermonde_model_sum (M : ℕ) (Λ : ℝ) :
    (∑ t ∈ range (M + 1), (M.choose t : ℝ) * ((M + t).choose t : ℝ) *
        (Λ ^ (M + t) / ((M + t).factorial : ℝ))) =
      (Λ ^ M / (M.factorial : ℝ)) *
        ∑ t ∈ range (M + 1), (M.choose t : ℝ) * (Λ ^ t / (t.factorial : ℝ)) := by
  simp_rw [vandermonde_factorial_term]
  exact (mul_sum _ _ _).symm

theorem binomial_factorial_sum_le (M : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (∑ t ∈ range (M + 1), (M.choose t : ℝ) * (Λ ^ t / (t.factorial : ℝ))) ≤
      (1 + Λ) ^ M := by
  calc
    _ ≤ ∑ t ∈ range (M + 1), (M.choose t : ℝ) * Λ ^ t := by
      apply sum_le_sum
      intro t ht
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_self (pow_nonneg hΛ t) (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos t))
    _ = (1 + Λ) ^ M := by
      rw [add_comm (1 : ℝ) Λ, add_pow]
      simp only [one_pow, mul_one, mul_comm]

theorem vandermonde_model_sum_le (M : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (∑ t ∈ range (M + 1), (M.choose t : ℝ) * ((M + t).choose t : ℝ) *
        (Λ ^ (M + t) / ((M + t).factorial : ℝ))) ≤
      (Λ ^ M / (M.factorial : ℝ)) * (1 + Λ) ^ M := by
  rw [vandermonde_model_sum]
  exact mul_le_mul_of_nonneg_left (binomial_factorial_sum_le M hΛ) (by positivity)

end LambertDigits.Digits.Foundation.Resonant
