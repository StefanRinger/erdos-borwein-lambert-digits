import LambertDigits.Digits.Laws.PoissonMoments
import LambertDigits.Certificates.ExpConstants

/-! A quantitative Poisson truncation remainder for the actual column law. -/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace LambertDigits.Certificates

noncomputable section

theorem poissonOne_real_singleton (n : ℕ) :
    LambertDigits.Digits.Laws.poissonOne.real {n} =
      Real.exp (-1) / (n.factorial : ℝ) := by
  simpa [LambertDigits.Digits.Laws.poissonOne] using
    poissonMeasure_real_singleton (1 : ℝ≥0) n

theorem poissonOne_real_range (J : ℕ) :
    LambertDigits.Digits.Laws.poissonOne.real (↑(range J) : Set ℕ) =
      Real.exp (-1) * ∑ n ∈ range J, (1 : ℝ) / (n.factorial : ℝ) := by
  rw [← sum_measureReal_singleton]
  simp_rw [poissonOne_real_singleton]
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  ring

theorem poissonOne_tail_le (J : ℕ) (hJ : 0 < J) :
    LambertDigits.Digits.Laws.poissonOne.real {n : ℕ | J ≤ n} ≤
      ((J : ℝ) + 1) / ((J.factorial : ℝ) * J) := by
  have hset : {n : ℕ | J ≤ n} = (↑(range J) : Set ℕ)ᶜ := by
    ext n
    simp
  rw [hset, probReal_compl_eq_one_sub (by measurability), poissonOne_real_range]
  let S : ℝ := ∑ n ∈ range J, (1 : ℝ) / (n.factorial : ℝ)
  let C : ℝ := ((J : ℝ) + 1) / ((J.factorial : ℝ) * J)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have he : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hbound : Real.exp 1 ≤ S + C := by
    simpa [S, C] using
      (Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) hJ)
  have hmult := mul_le_mul_of_nonneg_left hbound he
  have hC := mul_le_of_le_one_left hc he1
  change 1 - Real.exp (-1) * S ≤ C
  nlinarith

theorem poissonOne_tail_twenty_le :
    LambertDigits.Digits.Laws.poissonOne.real {n : ℕ | 20 < n} ≤
      22 / (21 * (Nat.factorial 21 : ℝ)) := by
  have h := poissonOne_tail_le 21 (by decide)
  have hset : {n : ℕ | 20 < n} = {n : ℕ | 21 ≤ n} := by
    ext n
    simp only [Set.mem_setOf_eq]
    omega
  rw [hset]
  norm_num at h ⊢
  exact h

theorem qTwo_poisson_cutoff_error_lt :
    (120 : ℝ) * (22 / (21 * (Nat.factorial 21 : ℝ))) <
      1 / (10 : ℝ) ^ 17 := by
  norm_num

end
end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.poissonOne_tail_le
#print axioms LambertDigits.Certificates.poissonOne_tail_twenty_le
#print axioms LambertDigits.Certificates.qTwo_poisson_cutoff_error_lt
