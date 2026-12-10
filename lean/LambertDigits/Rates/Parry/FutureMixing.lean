import LambertDigits.Rates.Parry.MatrixMixing

/-!
# Past and future weights in an actual finite Markov kernel

The estimates are valid for all nonnegative finite past weights and future
likelihoods. In particular no positive-probability event is divided out.
This is the finite summation step in quantitative Parry mixing.
-/
noncomputable section
open Finset Matrix
open scoped Classical
namespace LambertDigits.Rates.Parry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual matrix formula for a joint past/future event. -/
def pastFutureMass (P : Matrix ι ι ℝ) (past future : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i, past i * ∑ j, (P ^ n) i j * future j

/-- The stationary mass of a future event, from its state likelihoods. -/
def futureMass (π future : ι → ℝ) : ℝ := ∑ j, π j * future j

/-- Relative entry bounds control any nonnegative future likelihood. -/
theorem row_future_error {Q : Matrix ι ι ℝ} {π future : ι → ℝ} {E : ℝ}
    (hπ : ∀ j, 0 < π j) (hf : ∀ j, 0 ≤ future j)
    (hentry : ∀ i j, |Q i j / π j - 1| ≤ E) (i : ι) :
    |(∑ j, Q i j * future j) - futureMass π future| ≤ E * futureMass π future := by
  have hpoint (j : ι) : |Q i j - π j| ≤ E * π j := by
    have heq : Q i j - π j = (Q i j / π j - 1) * π j := by
      field_simp [(hπ j).ne']
      <;> ring
    rw [heq, abs_mul, abs_of_pos (hπ j)]
    exact mul_le_mul_of_nonneg_right (hentry i j) (hπ j).le
  calc
    _ = |∑ j, (Q i j - π j) * future j| := by
      congr 1
      simp only [futureMass, sub_mul, sum_sub_distrib]
    _ ≤ ∑ j, |(Q i j - π j) * future j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (E * π j) * future j := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (hf j)]
      exact mul_le_mul_of_nonneg_right (hpoint j) (hf j)
    _ = E * futureMass π future := by
      simp only [futureMass, mul_sum, mul_assoc]

/-- The state-row estimate survives arbitrary nonnegative past mixing. -/
theorem past_future_error_of_entry {P : Matrix ι ι ℝ} {π past future : ι → ℝ} {E : ℝ}
    (hπ : ∀ j, 0 < π j) (hpast : ∀ i, 0 ≤ past i) (hfuture : ∀ j, 0 ≤ future j)
    (n : ℕ) (hentry : ∀ i j, |(P ^ n) i j / π j - 1| ≤ E) :
    |pastFutureMass P past future n - (∑ i, past i) * futureMass π future| ≤
      E * (∑ i, past i) * futureMass π future := by
  have hrow := row_future_error hπ hfuture hentry
  calc
    _ = |∑ i, past i * ((∑ j, (P ^ n) i j * future j) - futureMass π future)| := by
      congr 1
      simp only [pastFutureMass, mul_sub, sum_sub_distrib, sum_mul]
    _ ≤ ∑ i, |past i * ((∑ j, (P ^ n) i j * future j) - futureMass π future)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, past i * (E * futureMass π future) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hpast i)]
      exact mul_le_mul_of_nonneg_left (hrow i) (hpast i)
    _ = E * (∑ i, past i) * futureMass π future := by rw [← sum_mul]; ring

variable [Nonempty ι]

/-- the explicit matrix constants control
every joint past/future event represented by its actual state weights. -/
theorem past_future_mixing {P : Matrix ι ι ℝ} {π past future : ι → ℝ} {m : ℕ}
    (hP : P ∈ rowStochastic ℝ ι) (hπpos : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1)
    (hstat : π ᵥ* P = π) (hm : 0 < m) (hpos : ∀ i j, 0 < (P ^ m) i j)
    (hpast : ∀ i, 0 ≤ past i) (hfuture : ∀ j, 0 ≤ future j) (n : ℕ) :
    |pastFutureMass P past future n - (∑ i, past i) * futureMass π future| ≤
      mixingConstant P π m * mixingRate P π m ^ n *
        (∑ i, past i) * futureMass π future :=
  past_future_error_of_entry hπpos hpast hfuture n
    (relative_entry_mixing hP hπpos hπsum hstat hm hpos n)

/-- The one-sided ψ-mixing bound, including zero past or future masses. -/
theorem past_future_upper {P : Matrix ι ι ℝ} {π past future : ι → ℝ} {m : ℕ}
    (hP : P ∈ rowStochastic ℝ ι) (hπpos : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1)
    (hstat : π ᵥ* P = π) (hm : 0 < m) (hpos : ∀ i j, 0 < (P ^ m) i j)
    (hpast : ∀ i, 0 ≤ past i) (hfuture : ∀ j, 0 ≤ future j) (n : ℕ) :
    pastFutureMass P past future n ≤
      (1 + mixingConstant P π m * mixingRate P π m ^ n) *
        (∑ i, past i) * futureMass π future := by
  have h := (le_abs_self _).trans (past_future_mixing hP hπpos hπsum hstat hm hpos hpast hfuture n)
  nlinarith

end LambertDigits.Rates.Parry

#print axioms LambertDigits.Rates.Parry.past_future_mixing
#print axioms LambertDigits.Rates.Parry.past_future_upper
