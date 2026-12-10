import LambertDigits.Foundations.Analytic.SignedPrefixBounds
import LambertDigits.Digits.Laws.MarksDensitiesExistence

/-! # Finite exceptional-event bounds on signed source prefixes -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-global-bad (Equation C.9), finite union over arbitrary
signed shifts after one-shift costs have been established. -/
theorem signedUnionIndicatorLe (S : Finset ℕ) (T : Finset ℤ)
    (bad : ℕ → Prop) (B : ℝ)
    (hsite : ∀ b ∈ T,
      (∑ n ∈ S, if bad (signedSource n b) then (1 : ℝ) else 0) ≤ B) :
    (∑ n ∈ S, if ∃ b ∈ T, bad (signedSource n b) then (1 : ℝ) else 0) ≤
      (T.card : ℝ) * B := by
  calc
    _ ≤ ∑ n ∈ S, ∑ b ∈ T,
        if bad (signedSource n b) then (1 : ℝ) else 0 :=
      sum_le_sum (fun n hn => LambertDigits.Arithmetic.Model.finite_union_indicator_le T _)
    _ = ∑ b ∈ T, ∑ n ∈ S,
        if bad (signedSource n b) then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ _b ∈ T, B := sum_le_sum hsite
    _ = _ := by simp

/-- Paper: eq:res-global-bad (Equation C.9), one actual shifted
divisibility event is paid by the exact positive-prefix multiple count. -/
theorem signedDivisibilityCountLe (S : Finset ℕ) (b : ℤ) (V : ℕ)
    {d : ℕ} (hd : 0 < d)
    (hS : ∀ n ∈ S, 1 ≤ (n : ℤ) + b ∧ (n : ℤ) + b ≤ (V : ℤ)) :
    (∑ n ∈ S, if d ∣ signedSource n b then (1 : ℝ) else 0) ≤ (V : ℝ) / d := by
  exact (signedSourceSumLePrefix S b V
    (fun m => if d ∣ m then (1 : ℝ) else 0) hS
    (fun m => by split_ifs <;> norm_num)).trans
      (LambertDigits.Arithmetic.Model.prefix_divisibility_indicator_le V hd)

/-- Paper: eq:res-global-bad (Equation C.9), the literal prime-square
event is bounded using the original all-integer-square event only as a majorant. -/
theorem signedPrimeSquareCountLe (S : Finset ℕ) (b : ℤ) (V : ℕ)
    {P : ℕ} (hP : 1 ≤ P)
    (hS : ∀ n ∈ S, 1 ≤ (n : ℤ) + b ∧ (n : ℤ) + b ≤ (V : ℤ)) :
    (∑ n ∈ S,
      if ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ signedSource n b
      then (1 : ℝ) else 0) ≤ (V : ℝ) / P := by
  calc
    _ ≤ ∑ n ∈ S,
        if LambertDigits.Digits.Laws.HasLargeSquare P (signedSource n b) then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases hp : ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ signedSource n b
      · obtain ⟨p, hprime, hPp, hdiv⟩ := hp
        have hs : LambertDigits.Digits.Laws.HasLargeSquare P (signedSource n b) := ⟨p, hPp, hdiv⟩
        simp [hs, show ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ signedSource n b from
          by exact ⟨p, hprime, hPp, hdiv⟩]
      · simp only [hp, if_false]
        positivity
    _ ≤ ∑ m ∈ Icc 1 V, if LambertDigits.Digits.Laws.HasLargeSquare P m then (1 : ℝ) else 0 :=
      signedSourceSumLePrefix S b V
        (fun m => if LambertDigits.Digits.Laws.HasLargeSquare P m then (1 : ℝ) else 0) hS
        (fun m => by split_ifs <;> norm_num)
    _ = (((Icc 1 V).filter (LambertDigits.Digits.Laws.HasLargeSquare P)).card : ℝ) := by
      simp only [Finset.sum_boole]
    _ ≤ _ := LambertDigits.Digits.Laws.largeSquare_count_le_div hP V

/-- Paper: eq:res-global-bad (Equation C.9), the full outside Omega
count with multiplicities is controlled on each signed source prefix. -/
theorem signedOmegaTailCountLe (A : Set ℕ) (S : Finset ℕ) (b : ℤ) (V : ℕ)
    {z B : ℝ} (hz1 : 1 < z) (hz2 : z < 2)
    (hS : ∀ n ∈ S, 1 ≤ (n : ℤ) + b ∧ (n : ℤ) + b ≤ (V : ℤ)) :
    (∑ n ∈ S, if B < (OmegaIn A (signedSource n b) : ℝ) then (1 : ℝ) else 0) ≤
      z ^ (-B) * (V : ℝ) *
        exp ((z - 1) * ∑ p ∈ V.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ +
          momentError z) := by
  have hz0 : 0 ≤ z := by linarith
  calc
    _ ≤ ∑ n ∈ S, z ^ (-B) * z ^ OmegaIn A (signedSource n b) := by
      apply sum_le_sum
      intro n hn
      simpa only [mul_one] using omega_deletion_le
        (b := 1) (k := OmegaIn A (signedSource n b)) (B := B) (by norm_num) hz1
    _ = z ^ (-B) * ∑ n ∈ S, z ^ OmegaIn A (signedSource n b) := by rw [mul_sum]
    _ ≤ z ^ (-B) * ∑ n ∈ Icc 1 V, z ^ OmegaIn A n :=
      mul_le_mul_of_nonneg_left
        (signedSourceSumLePrefix S b V _ hS (fun n => pow_nonneg hz0 _)) (by positivity)
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left (moment_prefix_nat_le A hz1.le hz2 V)
        (show 0 ≤ z ^ (-B) from by positivity)
      simpa only [mul_assoc] using hm

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.signedUnionIndicatorLe
#print axioms LambertDigits.Foundations.Analytic.signedDivisibilityCountLe
#print axioms LambertDigits.Foundations.Analytic.signedPrimeSquareCountLe
#print axioms LambertDigits.Foundations.Analytic.signedOmegaTailCountLe
