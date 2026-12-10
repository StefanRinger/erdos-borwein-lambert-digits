import LambertDigits.Certificates.E2CalculationFast
import LambertDigits.Certificates.ExpConstants

/-! Positive integer-grid convolutions remain below the exact finite coefficients. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

def e2AddGrid (S C : ℕ) (w : Fin (C + 1) → ℕ) : ℕ → Fin (C + 1) → ℕ
  | 0 => fun n => if n.val = 0 then S else 0
  | m + 1 => e2RoundedAdd S C w (e2AddGrid S C w m)

def e2CarryGrid (S C : ℕ) (w : Fin (C + 1) → ℕ) : ℕ → Fin (C + 1) → ℕ
  | 0 => fun n => if n.val = 0 then S else 0
  | m + 1 => e2RoundedCarry S C w (e2CarryGrid S C w m)

def e2FiniteCarryCoefficient (C m : ℕ) (w : Fin (C + 1) → ℚ) (n : ℕ) : ℚ :=
  ∑ a : Fin m → Fin (C + 1),
    if carryNat m (boundedColumnVector a) = n then ∏ j, w (a j) else 0

theorem e2Histogram_fin_val (C : ℕ) (w : Fin (C + 1) → ℚ) (s : Fin (C + 1)) :
    e2Histogram (fun a : Fin (C + 1) => a.val) w s.val = w s := by
  simp [e2Histogram, Fin.val_inj]

theorem e2AddKernel_le_finiteSum (C m : ℕ) (w : Fin (C + 1) → ℚ)
    (hw : ∀ s, 0 ≤ w s) (n : Fin (C + 1)) :
    e2Kernel C (fun s c => s + c) w
      (fun c => e2FiniteSumCoefficient C m w c.val) n ≤
      e2FiniteSumCoefficient C (m + 1) w n.val := by
  have hh := e2Kernel_hist_le C (fun s c => s + c)
    (fun s : Fin (C + 1) => s.val)
    (fun a : Fin m → Fin (C + 1) => ∑ j, (a j).val)
    (weightB := fun a : Fin m → Fin (C + 1) => ∏ j : Fin m, w (a j))
    hw (fun a => Finset.prod_nonneg fun j _ => hw (a j)) n
  simp only [e2Histogram_fin_val] at hh
  change e2Kernel C (fun s c => s + c) w
      (fun c => e2FiniteSumCoefficient C m w c.val) n ≤ _ at hh
  apply hh.trans_eq
  unfold e2FiniteSumCoefficient
  rw [e2Sum_fin_succ_vectors]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro a ha
  simp [Fin.sum_univ_succ, Fin.prod_univ_succ]

theorem e2CarryKernel_le_finiteCarry (C m : ℕ) (w : Fin (C + 1) → ℚ)
    (hw : ∀ s, 0 ≤ w s) (n : Fin (C + 1)) :
    e2Kernel C (fun s c => (s + c) / 2) w
      (fun c => e2FiniteCarryCoefficient C m w c.val) n ≤
      e2FiniteCarryCoefficient C (m + 1) w n.val := by
  have hh := e2Kernel_hist_le C (fun s c => (s + c) / 2)
    (fun s : Fin (C + 1) => s.val)
    (fun a : Fin m → Fin (C + 1) => carryNat m (boundedColumnVector a))
    (weightB := fun a : Fin m → Fin (C + 1) => ∏ j : Fin m, w (a j))
    hw (fun a => Finset.prod_nonneg fun j _ => hw (a j)) n
  simp only [e2Histogram_fin_val] at hh
  change e2Kernel C (fun s c => (s + c) / 2) w
      (fun c => e2FiniteCarryCoefficient C m w c.val) n ≤ _ at hh
  apply hh.trans_eq
  unfold e2FiniteCarryCoefficient
  rw [e2Sum_fin_succ_vectors]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro a ha
  simp [carryNat, boundedColumnVector, Fin.prod_univ_succ] <;> rfl

theorem e2AddGrid_lower (S C : ℕ) (hS : 0 < S) (w : Fin (C + 1) → ℕ)
    (m : ℕ) (n : Fin (C + 1)) :
    e2GridWeight S C (e2AddGrid S C w m) n ≤
      e2FiniteSumCoefficient C m (e2GridWeight S C w) n.val := by
  induction m generalizing n with
  | zero =>
      have hS' : (S : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
      by_cases hn : n = 0
      · subst n
        simp [e2AddGrid, e2GridWeight, e2FiniteSumCoefficient, hS']
      · simp [e2AddGrid, e2GridWeight, e2FiniteSumCoefficient, hn, eq_comm]
  | succ m ih =>
      simp only [e2AddGrid, e2RoundedAdd_eq]
      exact (e2RoundedKernel_le_of_le S C hS (fun s c => s + c) w
        (e2AddGrid S C w m) (fun _ => le_rfl) ih n).trans
          (e2AddKernel_le_finiteSum C m _ (e2GridWeight_nonneg _ _ _) n)

theorem e2CarryGrid_hist_lower (S C : ℕ) (hS : 0 < S) (w : Fin (C + 1) → ℕ)
    (m : ℕ) (n : Fin (C + 1)) :
    e2GridWeight S C (e2CarryGrid S C w m) n ≤
      e2FiniteCarryCoefficient C m (e2GridWeight S C w) n.val := by
  induction m generalizing n with
  | zero =>
      have hS' : (S : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
      by_cases hn : n = 0
      · subst n
        simp [e2CarryGrid, e2GridWeight, e2FiniteCarryCoefficient, carryNat, hS']
      · simp [e2CarryGrid, e2GridWeight, e2FiniteCarryCoefficient, carryNat, hn, eq_comm]
  | succ m ih =>
      simp only [e2CarryGrid, e2RoundedCarry_eq]
      exact (e2RoundedKernel_le_of_le S C hS (fun s c => (s + c) / 2) w
        (e2CarryGrid S C w m) (fun _ => le_rfl) ih n).trans
          (e2CarryKernel_le_finiteCarry C m _ (e2GridWeight_nonneg _ _ _) n)

theorem e2CarryGrid_test_lower (S C : ℕ) (hS : 0 < S) (w : Fin (C + 1) → ℕ)
    (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((∑ c : Fin (C + 1), if P c.val then e2CarryGrid S C w m c else 0 : ℕ) : ℚ) / S ≤
      ∑ a : Fin m → Fin (C + 1),
        if P (carryNat m (boundedColumnVector a)) then
          ∏ j, e2GridWeight S C w (a j) else 0 := by
  let test : ℕ → ℚ := fun n => if P n then 1 else 0
  have ht (n : ℕ) : 0 ≤ test n := by dsimp [test]; split_ifs <;> norm_num
  have hw (a : Fin m → Fin (C + 1)) : 0 ≤ ∏ j, e2GridWeight S C w (a j) :=
    Finset.prod_nonneg fun j _ => e2GridWeight_nonneg _ _ _ _
  calc
    _ = ∑ c : Fin (C + 1), e2GridWeight S C (e2CarryGrid S C w m) c * test c.val := by
      simp only [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro c hc
      dsimp [e2GridWeight, test]
      split_ifs <;> simp
    _ ≤ ∑ c : Fin (C + 1),
        e2FiniteCarryCoefficient C m (e2GridWeight S C w) c.val * test c.val := by
      apply Finset.sum_le_sum
      intro c hc
      exact mul_le_mul_of_nonneg_right (e2CarryGrid_hist_lower S C hS w m c) (ht c.val)
    _ ≤ ∑ a : Fin m → Fin (C + 1),
        (∏ j, e2GridWeight S C w (a j)) * test (carryNat m (boundedColumnVector a)) :=
      e2NatFiber_sum_le C (fun a => carryNat m (boundedColumnVector a)) hw test ht
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      dsimp [test]
      split_ifs <;> simp

theorem e2CarryGrid_even_lower (S C : ℕ) (hS : 0 < S) (w : Fin (C + 1) → ℕ)
    (m : ℕ) :
    ((∑ c : Fin (C + 1), if c.val % 2 = 0 then e2CarryGrid S C w m c else 0 : ℕ) : ℚ) / S ≤
      e2FiniteCarryEvenCoefficient C m (e2GridWeight S C w) :=
  e2CarryGrid_test_lower S C hS w m (fun n => n % 2 = 0)

theorem e2CarryGrid_odd_lower (S C : ℕ) (hS : 0 < S) (w : Fin (C + 1) → ℕ)
    (m : ℕ) :
    ((∑ c : Fin (C + 1), if c.val % 2 ≠ 0 then e2CarryGrid S C w m c else 0 : ℕ) : ℚ) / S ≤
      e2FiniteCarryOddCoefficient C m (e2GridWeight S C w) :=
  e2CarryGrid_test_lower S C hS w m (fun n => n % 2 ≠ 0)

/-- Finite Poisson-count mixture, each summand rounded down on the same grid. -/
def e2ColumnMixGrid (S C M A B : ℕ) (w : Fin (C + 1) → ℕ) (n : Fin (C + 1)) : ℕ :=
  ∑ k ∈ Finset.range (M + 1), e2AddGrid S C w k n * A / (B * k.factorial)

theorem e2ColumnMixGrid_lower (S C M A B : ℕ) (hS : 0 < S)
    (w : Fin (C + 1) → ℕ) (n : Fin (C + 1)) :
    e2GridWeight S C (e2ColumnMixGrid S C M A B w) n ≤
      e2FinitePoissonCoefficient C M ((A : ℚ) / B) (e2GridWeight S C w) n.val := by
  change ((∑ k ∈ Finset.range (M + 1),
    e2AddGrid S C w k n * A / (B * k.factorial) : ℕ) : ℚ) / S ≤ _
  rw [Nat.cast_sum, Finset.sum_div]
  unfold e2FinitePoissonCoefficient
  apply Finset.sum_le_sum
  intro k hk
  calc
    _ ≤ ((A : ℚ) / B) / (k.factorial : ℚ) *
        e2GridWeight S C (e2AddGrid S C w k) n := by
      calc
        _ ≤ (((e2AddGrid S C w k n * A : ℕ) : ℚ) /
            ((B * k.factorial : ℕ) : ℚ)) / S :=
          div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg _)
        _ = _ := by
          simp only [Nat.cast_mul, e2GridWeight, div_eq_mul_inv, mul_inv_rev]
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (e2AddGrid_lower S C hS w k n) (by positivity)

end LambertDigits.Certificates

#check @LambertDigits.Certificates.e2AddGrid_lower
#print axioms LambertDigits.Certificates.e2AddGrid_lower
#check @LambertDigits.Certificates.e2CarryGrid_hist_lower
#print axioms LambertDigits.Certificates.e2CarryGrid_hist_lower
#check @LambertDigits.Certificates.e2CarryGrid_even_lower
#print axioms LambertDigits.Certificates.e2CarryGrid_even_lower
#check @LambertDigits.Certificates.e2CarryGrid_odd_lower
#print axioms LambertDigits.Certificates.e2CarryGrid_odd_lower
#check @LambertDigits.Certificates.e2ColumnMixGrid_lower
#print axioms LambertDigits.Certificates.e2ColumnMixGrid_lower
