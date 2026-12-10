import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A finite rational bound for the odd reciprocal squares

The terms at 1 and 3 are kept exactly. The remaining terms telescope against
`1 / (4*k) - 1 / (4*(k+1))`. No infinite sum or value of the zeta function is
used.
-/

namespace LambertDigits.Digits.Foundation.BinaryObstruction

open Finset

private noncomputable def oddInvSq (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) + 1) ^ 2

private lemma oddInvSq_step_bound {x : ℝ} (hx : 0 < x) :
    1 / (2 * x + 1) ^ 2 ≤ 1 / (4 * x) - 1 / (4 * (x + 1)) := by
  have hden : 0 < 4 * x * (x + 1) := by positivity
  calc
    1 / (2 * x + 1) ^ 2 ≤ 1 / (4 * x * (x + 1)) :=
      one_div_le_one_div_of_le hden (by nlinarith)
    _ = 1 / (4 * x) - 1 / (4 * (x + 1)) := by
      have hx0 : x ≠ 0 := ne_of_gt hx
      have hx1 : x + 1 ≠ 0 := by positivity
      field_simp
      ring

private lemma oddInvSq_tail_le (K : ℕ) :
    (∑ k ∈ range K, oddInvSq (k + 2)) ≤
      1 / 8 - 1 / (4 * ((K : ℝ) + 2)) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have hterm : oddInvSq (K + 2) ≤
          1 / (4 * ((K : ℝ) + 2)) - 1 / (4 * ((K : ℝ) + 3)) := by
        have hs := oddInvSq_step_bound (x := (K : ℝ) + 2) (by positivity)
        norm_num [oddInvSq, Nat.cast_add, Nat.cast_ofNat, add_assoc] at hs ⊢
        exact hs
      calc
        _ ≤ (1 / 8 - 1 / (4 * ((K : ℝ) + 2))) +
            (1 / (4 * ((K : ℝ) + 2)) - 1 / (4 * ((K : ℝ) + 3))) :=
          add_le_add ih hterm
        _ = 1 / 8 - 1 / (4 * (((K + 1 : ℕ) : ℝ) + 2)) := by
          have hc : (((K + 1 : ℕ) : ℝ) + 2) = (K : ℝ) + 3 := by
            norm_num only [Nat.cast_add, Nat.cast_one]
            ring
          rw [hc]
          ring

private lemma sum_range_oddInvSq_le (K : ℕ) :
    (∑ k ∈ range K, oddInvSq k) ≤ (89 / 72 : ℝ) := by
  by_cases hK : K < 2
  · have hsmall : K = 0 ∨ K = 1 := by omega
    rcases hsmall with rfl | rfl <;> norm_num [oddInvSq]
  · have hK2 : 2 ≤ K := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK2
    have hshift : (∑ k ∈ range j, oddInvSq (2 + k)) =
        ∑ k ∈ range j, oddInvSq (k + 2) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.add_comm 2 k]
    have ht := oddInvSq_tail_le j
    have hnonneg : (0 : ℝ) ≤ 1 / (4 * ((j : ℝ) + 2)) := by positivity
    calc
      (∑ k ∈ range (2 + j), oddInvSq k) =
          1 + 1 / 9 + ∑ k ∈ range j, oddInvSq (k + 2) := by
        rw [Finset.sum_range_add, hshift]
        norm_num [oddInvSq, Finset.sum_range_succ]
      _ ≤ 1 + 1 / 9 + (1 / 8 - 1 / (4 * ((j : ℝ) + 2))) :=
        add_le_add_right ht _
      _ ≤ (89 / 72 : ℝ) := by linarith

/-- An entirely finite bound, including the cases `D = 0, 1, 2`. -/
theorem sum_odd_inv_sq_le (D : ℕ) :
    (∑ d ∈ (Finset.Ioc 0 D).filter Odd, (1 : ℝ) / (d : ℝ) ^ 2) ≤
      (89 / 72 : ℝ) := by
  let s := (Finset.Ioc 0 D).filter Odd
  have hodd (d : ℕ) (hd : d ∈ s) : d = 2 * (d / 2) + 1 := by
    have hmod := Nat.odd_iff.mp (Finset.mem_filter.mp hd).2
    omega
  have hinj : Set.InjOn (fun d : ℕ => d / 2) (s : Set ℕ) := by
    intro a ha b hb hab
    change a / 2 = b / 2 at hab
    have ha' := hodd a ha
    have hb' := hodd b hb
    omega
  have hsubset : s.image (fun d : ℕ => d / 2) ⊆ range (D + 1) := by
    intro k hk
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    have hdD : d ≤ D := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).2
    have hdiv := Nat.div_le_self d 2
    exact Finset.mem_range.mpr (by omega)
  calc
    (∑ d ∈ s, (1 : ℝ) / (d : ℝ) ^ 2) =
        ∑ d ∈ s, oddInvSq (d / 2) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hc : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hodd d hd
      simp only [oddInvSq, hc]
    _ = ∑ k ∈ s.image (fun d : ℕ => d / 2), oddInvSq k :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ range (D + 1), oddInvSq k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro k hk hks
        unfold oddInvSq
        positivity)
    _ ≤ (89 / 72 : ℝ) := sum_range_oddInvSq_le _

end LambertDigits.Digits.Foundation.BinaryObstruction
