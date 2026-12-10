import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.MarkedPatterns

/-!
# Good tuples: derived first and second moments

All hypotheses are individual exact-core or extra-prime pattern counts.
The first moment is not an input: it is obtained by the index Markov bound
and the literal marked-pattern expansion.  The second moment is derived
from the exact Vandermonde identity.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant.ArithmeticSieveData

noncomputable def markedCoefficient (Q : Finset ℕ) (L : ℕ) (ε₀ ε₁ : ℝ) : ℝ :=
  (L : ℝ) * (1 + ε₀) + (1 + ε₁) * (∑ p ∈ Q, (p : ℝ)⁻¹)

noncomputable def markedRemainder (Q : Finset ℕ) (L : ℕ) (R₀ R₁ : ℝ) : ℝ :=
  (L : ℝ) * R₀ + Q.card * R₁

theorem markedCoefficient_nonneg (Q : Finset ℕ) (L : ℕ) (ε₀ ε₁ : ℝ)
    (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) : 0 ≤ markedCoefficient Q L ε₀ ε₁ := by
  unfold markedCoefficient
  positivity

theorem markedHitTotal_le (D : ArithmeticSieveData) (M : ℕ)
    (Q : Finset ℕ) (F : ℕ → ℕ → ℕ) (L : ℕ)
    (ε₀ R₀ ε₁ R₁ : ℝ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hbase : D.RawExactPatternEstimate M ε₀ R₀)
    (hextra : D.RawExtraPrimePatternUpper M Q ε₁ R₁)
    (hF : ∀ n ∈ D.sample, ∀ i ∈ D.shifts,
      F n i ≤ L + primeCountIn Q (n + i)) :
    D.markedHitTotal M F ≤ (M : ℝ) *
      (markedCoefficient Q L ε₀ ε₁ * elementarySum D.shifts D.intensity M +
        (D.patternCount M : ℝ) * markedRemainder Q L R₀ R₁) := by
  unfold markedHitTotal
  calc
    _ ≤ ∑ u ∈ D.shifts.powersetCard M, ∑ _i ∈ u,
        (markedCoefficient Q L ε₀ ε₁ * (∏ j ∈ u, D.intensity j) +
          (((Fintype.piFinset (fun (j : u) => D.family j)).filter
            (DisjointPattern u)).card : ℝ) * markedRemainder Q L R₀ R₁) := by
      apply sum_le_sum
      intro u hu
      apply sum_le_sum
      intro i hi
      exact D.marked_coordinate_upper M Q F L ε₀ R₀ ε₁ R₁ hε₀ hε₁ hbase hextra hF u hu i hi
    _ = ∑ u ∈ D.shifts.powersetCard M,
        ((M : ℝ) * markedCoefficient Q L ε₀ ε₁ * (∏ j ∈ u, D.intensity j) +
          (M : ℝ) * (((Fintype.piFinset (fun (j : u) => D.family j)).filter
            (DisjointPattern u)).card : ℝ) * markedRemainder Q L R₀ R₁) := by
      apply sum_congr rfl
      intro u hu
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hu).2]
      ring
    _ = _ := by
      unfold elementarySum patternCount admissiblePatternCount
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, Nat.cast_sum]
      ring

theorem expected_goodTuple_loss_from_raw (D : ArithmeticSieveData) (M : ℕ)
    (Q : Finset ℕ) (F : ℕ → ℕ → ℕ) (L R : ℕ) (q : ℝ)
    (ε₀ R₀ ε₁ R₁ : ℝ) (hM : 0 < M) (hR : 0 < R) (hq : 0 < q)
    (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hbase : D.RawExactPatternEstimate M ε₀ R₀)
    (hextra : D.RawExtraPrimePatternUpper M Q ε₁ R₁)
    (hF : ∀ n ∈ D.sample, ∀ i ∈ D.shifts,
      F n i ≤ L + primeCountIn Q (n + i)) :
    (∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose M : ℝ)) -
        (∑ n ∈ D.sample, D.weight n * (D.goodTupleNumber M F R q n : ℝ)) ≤
      (markedCoefficient Q L ε₀ ε₁ * elementarySum D.shifts D.intensity M +
        (D.patternCount M : ℝ) * markedRemainder Q L R₀ R₁) / (q * R) := by
  have hmark := D.expected_goodTuple_loss_le M F R q hM hR hq
  have hraw := D.markedHitTotal_le M Q F L ε₀ R₀ ε₁ R₁ hε₀ hε₁ hbase hextra hF
  have hden : 0 < q * (M : ℝ) * R := by positivity
  have hdiv := div_le_div_of_nonneg_right hraw hden.le
  have hc : (M : ℝ) *
      (markedCoefficient Q L ε₀ ε₁ * elementarySum D.shifts D.intensity M +
        (D.patternCount M : ℝ) * markedRemainder Q L R₀ R₁) / (q * M * R) =
      (markedCoefficient Q L ε₀ ε₁ * elementarySum D.shifts D.intensity M +
        (D.patternCount M : ℝ) * markedRemainder Q L R₀ R₁) / (q * R) := by
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
    field_simp
  rw [hc] at hdiv
  exact hmark.trans hdiv

theorem goodTuple_first_moment_from_raw (D : ArithmeticSieveData) (M : ℕ)
    (Q : Finset ℕ) (F : ℕ → ℕ → ℕ) (L R : ℕ) (q : ℝ)
    (ε₀ R₀ ε₁ R₁ : ℝ) (hM : 0 < M) (hR : 0 < R) (hq : 0 < q)
    (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hbase : D.RawExactPatternEstimate M ε₀ R₀)
    (hextra : D.RawExtraPrimePatternUpper M Q ε₁ R₁)
    (hF : ∀ n ∈ D.sample, ∀ i ∈ D.shifts,
      F n i ≤ L + primeCountIn Q (n + i)) :
    (1 - ε₀) * (elementarySum D.shifts D.intensity M - D.collisionWeight M) -
        (D.patternCount M : ℝ) * R₀ -
        (markedCoefficient Q L ε₀ ε₁ * elementarySum D.shifts D.intensity M +
          (D.patternCount M : ℝ) * markedRemainder Q L R₀ R₁) / (q * R) ≤
      ∑ n ∈ D.sample, D.weight n * (D.goodTupleNumber M F R q n : ℝ) := by
  have hfirst := (D.factorial_moment_bounds M ε₀ R₀ hbase).1
  have hloss := D.expected_goodTuple_loss_from_raw M Q F L R q ε₀ R₀ ε₁ R₁
    hM hR hq hε₀ hε₁ hbase hextra hF
  change (1 - ε₀) * (elementarySum D.shifts D.intensity M - D.collisionWeight M) -
      (D.patternCount M : ℝ) * R₀ ≤ _ at hfirst
  linarith

theorem goodTuple_second_moment_le_binomial (D : ArithmeticSieveData) (M : ℕ)
    (F : ℕ → ℕ → ℕ) (R : ℕ) (q : ℝ) :
    (∑ n ∈ D.sample, D.weight n * (D.goodTupleNumber M F R q n : ℝ) ^ 2) ≤
      ∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose M : ℝ) ^ 2 := by
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg n hn)
  have hle : (D.goodTupleNumber M F R q n : ℝ) ≤ (D.hitNumber n).choose M := by
    exact_mod_cast D.goodTupleNumber_le M F R q n
  have hnonneg : (0 : ℝ) ≤ D.goodTupleNumber M F R q n := by positivity
  nlinarith

end LambertDigits.Digits.Foundation.Resonant.ArithmeticSieveData
