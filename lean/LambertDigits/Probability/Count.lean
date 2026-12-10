import LambertDigits.Probability.Data

/-! Elementary counting identities: ordered pairs, real subtraction and incidences. -/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability
variable {J k : ℕ}

theorem hits_zero_or_one (x : path J k) (i : Fin k) (a : Fin J) :
    hits x i a = 0 ∨ hits x i a = 1 := by
  unfold hits
  split_ifs <;> simp

theorem hits_nonneg (x : path J k) (i : Fin k) (a : Fin J) :
    0 ≤ hits x i a := by
  rcases hits_zero_or_one x i a with h | h <;> simp [h]

theorem hits_le_one (x : path J k) (i : Fin k) (a : Fin J) :
    hits x i a ≤ 1 := by
  rcases hits_zero_or_one x i a with h | h <;> simp [h]

@[simp] theorem hits_square (x : path J k) (i : Fin k) (a : Fin J) :
    hits x i a * hits x i a = hits x i a := by
  rcases hits_zero_or_one x i a with h | h <;> simp [h]

theorem N_eq_nat (x : path J k) (a : Fin J) :
    N x a = (hitCount x a : ℝ) := by
  simp [N, hits, hitCount]

theorem N_nonneg (x : path J k) (a : Fin J) : 0 ≤ N x a :=
  Finset.sum_nonneg fun i _ => hits_nonneg x i a

theorem pair_count_nonneg (x : path J k) (a : Fin J) : 0 ≤ pairCount x a := by
  unfold pairCount
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (hits_nonneg x i a) (hits_nonneg x j a)
  · exact le_rfl

/-- No natural subtraction: the factorial identity holds also at N=0. -/
theorem pair_count_eq_factorial (x : path J k) (a : Fin J) :
    pairCount x a = N x a * (N x a - 1) := by
  classical
  have splitPair (i j : Fin k) :
      hits x i a * hits x j a =
        (if i ≠ j then hits x i a * hits x j a else 0) +
        (if i = j then hits x i a else 0) := by
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  have hs : N x a * N x a = pairCount x a + N x a := by
    calc
      N x a * N x a = ∑ i, ∑ j, hits x i a * hits x j a := by
        simp only [N, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, ((if i ≠ j then hits x i a * hits x j a else 0) +
          (if i = j then hits x i a else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl (fun j _ => splitPair i j)
      _ = pairCount x a + N x a := by
        simp [Finset.sum_add_distrib, pairCount, N]
  nlinarith

theorem n_factorial_nonneg (x : path J k) (a : Fin J) :
    0 ≤ N x a * (N x a - 1) := by
  rw [← pair_count_eq_factorial]
  exact pair_count_nonneg x a

@[simp] theorem sum_hits_cells (x : path J k) (i : Fin k) :
    ∑ a, hits x i a = ((x i).card : ℝ) := by
  simp [hits]

/-- Double counting between sites and cells. -/
theorem sum_N (x : path J k) : ∑ a, N x a = ∑ i, ((x i).card : ℝ) := by
  simp only [N, Finset.sum_comm, sum_hits_cells]

namespace ReadField
variable {S : Type*} [Fintype S] (F : ReadField S J k)

/-- The pathwise incidence balance only on actually admissible paths. -/
theorem incidence_le {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (s : S) (x : path J k) (hx : F.P s x ≠ 0) :
    ∑ a, N x a ≤ I := by
  rw [sum_N]
  calc
    ∑ i, ((x i).card : ℝ) ≤ ∑ i, (m s i : ℝ) :=
      Finset.sum_le_sum fun i _ => by exact_mod_cast G.list s i (x i) (F.pAdmissible s x hx i)
    _ ≤ I := by exact_mod_cast G.sum s

/-- The expectation balance per initial value, without reference-intensity matching. -/
theorem expected_incidence_le {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (s : S) :
    ∑ a, expectation (F.P s) (fun x => N x a) ≤ I := by
  have hid : (∑ a, expectation (F.P s) (fun x => N x a)) =
      expectation (F.P s) (fun x => ∑ a, N x a) := by
    unfold expectation
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [hid]
  calc
    expectation (F.P s) (fun x => ∑ a, N x a) ≤
        expectation (F.P s) (fun _ => (I : ℝ)) := by
      unfold expectation
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : F.P s x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_left (F.incidence_le G s x hx) (F.P_nonneg s x)
    _ = I := by simp [expectation, ← Finset.sum_mul, F.P_sum]

theorem b_nonneg : 0 ≤ F.b := by
  unfold b
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (F.π_nonneg s)
    apply Finset.sum_nonneg
    intro a _
    exact expectation_nonneg (F.P_nonneg s) (fun x => N_nonneg x a)
  · exact Nat.cast_nonneg _

theorem P2_nonneg : 0 ≤ F.P2 := by
  unfold P2
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (F.π_nonneg s)
  apply Finset.sum_nonneg
  intro a _
  exact expectation_nonneg (F.P_nonneg s) (fun x => n_factorial_nonneg x a)

end ReadField
end LambertDigits.Probability
