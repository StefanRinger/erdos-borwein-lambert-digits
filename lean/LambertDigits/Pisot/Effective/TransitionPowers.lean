import LambertDigits.Rates.Parry.StationaryMatrices
import Mathlib.Data.Fintype.Powerset

/-! # A bound on the first strictly positive transition power -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace LambertDigits.Pisot.Rates.Effective

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

private theorem power_nonneg (hP : P ∈ rowStochastic ℝ ι) (a : ℕ) (i j : ι) :
    0 ≤ (P ^ a) i j :=
  nonneg_of_mem_rowStochastic ((rowStochastic ℝ ι).pow_mem hP a)

private theorem positive_path (hP : P ∈ rowStochastic ℝ ι) {a b : ℕ} {i j : ι}
    (h : 0 < (P ^ (a + b)) i j) :
    ∃ k, 0 < (P ^ a) i k ∧ 0 < (P ^ b) k j := by
  rw [pow_add, Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := (sum_pos_iff_of_nonneg (fun k _ =>
    mul_nonneg (power_nonneg hP a i k) (power_nonneg hP b k j))).mp h
  exact ⟨k, pos_of_mul_pos_left hk (power_nonneg hP b k j),
    pos_of_mul_pos_right hk (power_nonneg hP a i k)⟩

private theorem edge_le_power (hP : P ∈ rowStochastic ℝ ι) (a b : ℕ) (i j k : ι) :
    (P ^ a) i k * (P ^ b) k j ≤ (P ^ (a + b)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact single_le_sum (fun l _ =>
    mul_nonneg (power_nonneg hP a i l) (power_nonneg hP b l j)) (mem_univ k)

/-- Until the first strictly positive power, all supports are distinct.
Repeated supports would allow the intervening steps to be omitted. -/
theorem first_positive_power_le (hP : P ∈ rowStochastic ℝ ι) {m : ℕ}
    (hpos : ∀ i j, 0 < (P ^ m) i j)
    (hmin : ∀ n < m, ¬ (1 ≤ n ∧ ∀ i j, 0 < (P ^ n) i j)) :
    m ≤ 2 ^ (Fintype.card ι ^ 2) := by
  let S : Fin m → Set (ι × ι) := fun n => {p | 0 < (P ^ (n.val + 1)) p.1 p.2}
  have hmono (a b : Fin m) (he : S a = S b) : a.val ≤ b.val := by
    by_contra! hba
    let l := m - (a.val + 1)
    apply hmin (b.val + 1 + l) (by unfold l; omega)
    refine ⟨by omega, fun i j => ?_⟩
    have h : 0 < (P ^ (a.val + 1 + l)) i j := by
      rw [Nat.add_sub_of_le a.isLt]
      exact hpos i j
    obtain ⟨k, hk, hk'⟩ := positive_path hP h
    have hp : (i,k) ∈ S b := by rw [← he]; exact hk
    exact (mul_pos hp hk').trans_le (edge_le_power hP (b.val + 1) l i j k)
  have hinj : Function.Injective S := fun a b he =>
    Fin.ext (le_antisymm (hmono a b he) (hmono b a he.symm))
  simpa only [Fintype.card_fin, Fintype.card_set, Fintype.card_prod, sq] using
    Fintype.card_le_of_injective S hinj

/-- A positive entry receives at least the contribution of one path. -/
theorem positive_power_entry_ge (hP : P ∈ rowStochastic ℝ ι)
    {w : ℝ} (hw : 0 ≤ w) (hedge : ∀ i j, 0 < P i j → w ≤ P i j)
    (n : ℕ) (i j : ι) (h : 0 < (P ^ n) i j) :
    w ^ n ≤ (P ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    by_cases he : i = j
    · simp [he]
    · simp [he] at h
  | succ n ih =>
    obtain ⟨k, hk, hk'⟩ := positive_path (a := n) (b := 1) hP h
    have hlast : w ≤ (P ^ 1) k j := by
      rw [pow_one] at hk' ⊢
      exact hedge k j hk'
    rw [pow_succ w]
    exact (mul_le_mul (ih i k hk) hlast hw hk.le).trans (edge_le_power hP n 1 i j k)

/-- A bound on the number of states and a common lower bound on positive
entries control both the search length and the entries of its output. -/
theorem first_power_bounds (hP : P ∈ rowStochastic ℝ ι) {m l : ℕ}
    (hpos : ∀ i j, 0 < (P ^ m) i j)
    (hmin : ∀ n < m, ¬ (1 ≤ n ∧ ∀ i j, 0 < (P ^ n) i j))
    (hcard : Fintype.card ι ≤ l) {B : ℝ} (hB : 1 ≤ B)
    (hedge : ∀ i j, 0 < P i j → 1 / B ≤ P i j) :
    m ≤ 2 ^ (l ^ 2) ∧ ∀ i j, 1 / B ^ (2 ^ (l ^ 2) : ℕ) ≤ (P ^ m) i j := by
  have hm : m ≤ 2 ^ (l ^ 2) :=
    (first_positive_power_le hP hpos hmin).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hcard 2))
  refine ⟨hm, fun i j => ?_⟩
  have hb : 0 < B := zero_lt_one.trans_le hB
  have h := positive_power_entry_ge hP (by positivity) hedge m i j (hpos i j)
  rw [div_pow, one_pow] at h
  exact (one_div_le_one_div_of_le (pow_pos hb m)
    (pow_le_pow_right₀ hB hm)).trans h

end LambertDigits.Pisot.Rates.Effective
