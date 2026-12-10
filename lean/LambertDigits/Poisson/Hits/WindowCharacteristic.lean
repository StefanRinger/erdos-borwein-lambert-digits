import LambertDigits.Poisson.Hits.KernelAdapter
import LambertDigits.Poisson.Hits.WindowRecovery
import LambertDigits.Digits.Laws.Products

/-! # Literal transfer of the window characteristic function to LambertDigits.Digits.Laws
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Poisson.Hits

/-- The same bounded vector test as in `LambertDigits.Digits.Laws.testMinus`.
-/
def windowVectorTest {R : ℕ} (theta : Fin R → ℝ) (v : Fin R → ℕ) : ℂ :=
  LambertDigits.Digits.Laws.expI (∑ j, theta j * (v j : ℝ))

@[simp] theorem norm_window_vector_test {R : ℕ} (theta : Fin R → ℝ) (v : Fin R → ℕ) :
    ‖windowVectorTest theta v‖ = 1 := LambertDigits.Digits.Laws.norm_expI _

@[simp] theorem window_vector_test_hit_minus {R : ℕ} (theta : Fin R → ℝ) (m : ℕ) :
    windowVectorTest theta (fun j => LambertDigits.Digits.Laws.hitMinus (j.val + 1) m) =
      LambertDigits.Digits.Laws.testMinus R theta m := rfl

/-- The exponential conventions `iθ` and `θi` agree exactly. -/
theorem kernel_window_char_eq_vector_test {S : Type*} [Fintype S] {J k R : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) (s : S) (w : Fin R → Fin J)
    (theta : Fin R → ℝ) :
    F.windowChar s w theta =
      ∑ x, (F.P s x : ℂ) *
        windowVectorTest theta (fun j => LambertDigits.Probability.hitCount x (w j)) := by
  unfold LambertDigits.Probability.ReadField.windowChar LambertDigits.Probability.ReadField.expectationC
  apply sum_congr rfl
  intro x _
  congr 1
  unfold windowVectorTest LambertDigits.Digits.Laws.expI
  congr 1
  simp only [LambertDigits.Probability.N_eq_nat, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, mul_comm Complex.I]

/-- Targets equal to one give literally the endpoint Poisson product value. -/
theorem kernel_poisson_one_eq {S : Type*} [Fintype S] {J k R : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) (s : S) (w : Fin R → Fin J)
    (theta : Fin R → ℝ) :
    F.poissonKernel s w (fun _ _ => 1) theta = LambertDigits.Digits.Laws.poissonMinus R theta := by
  unfold LambertDigits.Probability.ReadField.poissonKernel LambertDigits.Digits.Laws.poissonMinus LambertDigits.Digits.Laws.expI
  simp only [Complex.ofReal_one, one_mul, mul_comm Complex.I]
  exact Complex.exp_sum _ _

/-- The restoration bound holds simultaneously in all Fourier parameters. -/
theorem window_char_lists_recovery {J k R : ℕ}
    (V : Finset (Fin R → Fin J)) (b : ℕ)
    (hueber : ∀ a, (V.filter fun w => ∃ j, w j = a).card ≤ b)
    (x y : Fin k → Finset (Fin J)) (hsub : ∀ i, x i ⊆ y i)
    (theta : Fin R → ℝ) :
    ‖windowTestMean V (LambertDigits.Arithmetic.Model.ReadField.hits x) (windowVectorTest theta) -
      windowTestMean V (LambertDigits.Arithmetic.Model.ReadField.hits y) (windowVectorTest theta)‖ ≤
      2 * b * (∑ i, ((y i \ x i).card : ℝ)) / V.card := by
  simpa only [mul_one] using window_test_mean_lists_recovery V b hueber
    x y hsub (windowVectorTest theta) 1 (by norm_num)
      (fun v => (norm_window_vector_test theta v).le)

#print axioms kernel_window_char_eq_vector_test
#print axioms kernel_poisson_one_eq
#print axioms window_char_lists_recovery

end LambertDigits.Poisson.Hits
