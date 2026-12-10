import LambertDigits.Probability.EntropyMean

/-! # The common entropy response under the actual past -/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Probability

/-- Paper: counting:entropy-response (Equation (the corresponding statement)), the actual
past and the fixed reference rows, with a possibly different finite
alphabet at every site. The total cost is the literal entropy chain sum.
-/
theorem countingEntropyResponseSum {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    {E : ι → Type*} [∀ i, Fintype (E i)]
    {P : Ω → ℝ} {w : ∀ i, Ω → E i → ℝ} {q : ∀ i, E i → ℝ}
    (hP : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1)
    (hw : ∀ i a b, 0 ≤ w i a b) (hw1 : ∀ i a, ∑ b, w i a b = 1)
    (hq : ∀ i b, 0 ≤ q i b) (hq1 : ∀ i, ∑ b, q i b = 1)
    (hwq : ∀ i a, absoluteContinuous (w i a) (q i))
    (T : ∀ i, Ω → E i → ℝ) (v : ι → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hmean : ∀ i b, expectation P (fun a => T i a b) = 0)
    (hplus : ∀ i b, expectation P (fun a => exp (θ * T i a b)) ≤ exp (θ^2 * v i))
    (hminus : ∀ i b, expectation P (fun a => exp (-θ * T i a b)) ≤ exp (θ^2 * v i)) :
    |∑ i, expectation P (fun a => ∑ b, (w i a b - q i b) * T i a b)| ≤
      (∑ i, expectation P (fun a => kl (w i a) (q i))) / θ + θ * ∑ i, v i := by
  calc
    _ ≤ ∑ i, |expectation P (fun a => ∑ b, (w i a b - q i b) * T i a b)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (expectation P (fun a => kl (w i a) (q i)) + θ^2 * v i) / θ := by
      apply sum_le_sum
      intro i _
      exact kl_innovation_mean_abs hP hP1 (hw i) (hw1 i) (hq i) (hq1 i)
        (hwq i) (T i) hθ (hmean i) (hplus i) (hminus i)
    _ = ∑ i, ((expectation P (fun a => kl (w i a) (q i))) / θ + θ * v i) := by
      apply sum_congr rfl
      intro i _
      field_simp [ne_of_gt hθ]
    _ = _ := by
      simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum]

/-- Paper: counting:entropy-response (Equation (the corresponding statement)), the stated
K/theta + theta*sum(v) form after identifying the proved entropy chain
sum. No independent replacement for the actual past is made.
-/
theorem countingEntropyResponse {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    {E : ι → Type*} [∀ i, Fintype (E i)]
    {P : Ω → ℝ} {w : ∀ i, Ω → E i → ℝ} {q : ∀ i, E i → ℝ}
    (hP : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1)
    (hw : ∀ i a b, 0 ≤ w i a b) (hw1 : ∀ i a, ∑ b, w i a b = 1)
    (hq : ∀ i b, 0 ≤ q i b) (hq1 : ∀ i, ∑ b, q i b = 1)
    (hwq : ∀ i a, absoluteContinuous (w i a) (q i))
    (T : ∀ i, Ω → E i → ℝ) (v : ι → ℝ) {θ K : ℝ} (hθ : 0 < θ)
    (hK : ∑ i, expectation P (fun a => kl (w i a) (q i)) = K)
    (hmean : ∀ i b, expectation P (fun a => T i a b) = 0)
    (hplus : ∀ i b, expectation P (fun a => exp (θ * T i a b)) ≤ exp (θ^2 * v i))
    (hminus : ∀ i b, expectation P (fun a => exp (-θ * T i a b)) ≤ exp (θ^2 * v i)) :
    |∑ i, expectation P (fun a => ∑ b, (w i a b - q i b) * T i a b)| ≤
      K / θ + θ * ∑ i, v i := by
  rw [← hK]
  exact countingEntropyResponseSum hP hP1 hw hw1 hq hq1 hwq T v hθ hmean hplus hminus

end LambertDigits.Pairs.Arithmetic
