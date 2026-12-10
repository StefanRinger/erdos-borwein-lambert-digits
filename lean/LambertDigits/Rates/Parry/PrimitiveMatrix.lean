import LambertDigits.Rates.Parry.StationaryMatrices

/-! # A common positive matrix power from a communicating state

Paths to and from one state, together with a positive self-loop there,
give one strictly positive power by padding all paths at that state.
-/
noncomputable section
open Finset Matrix
open scoped Classical
namespace LambertDigits.Rates.Parry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegative matrices retain nonnegative entries under powers. -/
theorem power_entry_nonneg {P : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (n : ℕ) (i j : ι) : 0 ≤ (P^n) i j := by
  induction n generalizing i j with
  | zero => simp only [pow_zero,Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
      rw [pow_succ,Matrix.mul_apply]
      exact sum_nonneg (fun k _=>mul_nonneg (ih i k) (hP k j))

/-- A positive two-step path gives a positive product entry. -/
theorem mul_entry_pos_of_path {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {i k j : ι} (ha : 0 < A i k) (hb : 0 < B k j) : 0 < (A*B) i j := by
  rw [Matrix.mul_apply]
  exact (mul_pos ha hb).trans_le
    (single_le_sum (fun z _=>mul_nonneg (hA i z) (hB z j)) (mem_univ k))

/-- Positive paths concatenate with their literal lengths. -/
theorem power_add_entry_pos {P : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {n m : ℕ} {i k j : ι} (hn : 0 < (P^n) i k) (hm : 0 < (P^m) k j) :
    0 < (P^(n+m)) i j := by
  rw [pow_add]
  exact mul_entry_pos_of_path (power_entry_nonneg hP n) (power_entry_nonneg hP m) hn hm

/-- Every length of waiting at a state with a positive self-loop is allowed. -/
theorem self_power_entry_pos {P : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {z : ι} (hz : 0 < P z z) (n : ℕ) : 0 < (P^n) z z := by
  induction n with
  | zero => simp
  | succ n ih =>
      exact power_add_entry_pos hP ih (by simpa using hz : 0 < (P^1) z z)

/-- one positive self-loop and actual paths
to and from its state give a common strictly positive matrix power. -/
theorem exists_positive_power_of_hub {P : Matrix ι ι ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (z : ι) (hz : 0 < P z z)
    (hto : ∀ i, ∃ n : ℕ, 0 < (P^n) i z)
    (hfrom : ∀ j, ∃ n : ℕ, 0 < (P^n) z j) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i j, 0 < (P^m) i j := by
  choose a ha using hto
  choose b hb using hfrom
  let m := 1 + univ.sup a + univ.sup b
  have hm : 1 ≤ m := by dsimp [m]; omega
  refine ⟨m,hm,?_⟩
  intro i j
  have haBound : a i ≤ univ.sup a := le_sup (mem_univ i)
  have hbBound : b j ≤ univ.sup b := le_sup (mem_univ j)
  have hab : a i + b j ≤ m := by dsimp [m]; omega
  let k := m-(a i+b j)
  have hleft := power_add_entry_pos hP (ha i) (self_power_entry_pos hP hz k)
  have hboth := power_add_entry_pos hP hleft (hb j)
  have he : a i+k+b j=m := by dsimp [k]; omega
  rwa [he] at hboth

/-- A communicating finite nonnegative matrix with a positive diagonal
entry is primitive, with no spectral or Perron--Frobenius premise. -/
theorem exists_positive_power_of_communication {P : Matrix ι ι ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (z : ι) (hz : 0 < P z z)
    (hcommunicate : ∀ i j, ∃ n : ℕ, 0 < (P^n) i j) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i j, 0 < (P^m) i j :=
  exists_positive_power_of_hub hP z hz (fun i=>hcommunicate i z)
    (fun j=>hcommunicate z j)

#print axioms exists_positive_power_of_hub
end LambertDigits.Rates.Parry
