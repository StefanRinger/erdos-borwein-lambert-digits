import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite dyadic decomposition for positive kernels with quadratic decay

A counting bound Aδ+B gives 2A+2LB. There is no logarithmic loss from
the number of dyadic levels.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem dyadic_kernel_point {L ρ K : ℝ} (hL : 0 < L)
    (hK : K ≤ L) (hdec : 0 < ρ → K ≤ 1 / (4 * L * ρ ^ 2))
    (H : ℕ) (hH : ρ < (2 : ℝ) ^ H / L) :
    K ≤ L * ∑ h ∈ range (H + 1), if ρ < (2 : ℝ) ^ h / L then (1 / 4 : ℝ) ^ h else 0 := by
  have hex : ∃ h : ℕ, ρ < (2 : ℝ) ^ h / L := ⟨H, hH⟩
  have hh := Nat.find_spec hex
  have hle := Nat.find_min' hex hH
  have hmain : K ≤ L * (1 / 4 : ℝ) ^ (Nat.find hex) := by
    cases heq : Nat.find hex with
    | zero => simpa only [heq, pow_zero, mul_one] using hK
    | succ n =>
      have hpre : (2 : ℝ) ^ n / L ≤ ρ := by
        apply le_of_not_gt
        exact Nat.find_min hex (by omega)
      have hρ : 0 < ρ := (by positivity : 0 < (2 : ℝ) ^ n / L).trans_le hpre
      have hp : (1 / 4 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ 2 = 1 := by
        calc
          _ = (1 / 4 : ℝ) ^ n * (4 : ℝ) ^ n := by
            congr 1
            rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
            norm_num
          _ = _ := by rw [← mul_pow]; norm_num
      have hid : (L * (1 / 4 : ℝ) ^ (n + 1)) *
          (4 * L * ((2 : ℝ) ^ n / L) ^ 2) = 1 := by
        rw [pow_succ]
        field_simp
        nlinarith [hp]
      have hmon := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ n / L) hpre 2)
        (by positivity : 0 ≤ (L * (1 / 4 : ℝ) ^ (n + 1)) * (4 * L))
      apply (hdec hρ).trans
      apply (div_le_iff₀ (by positivity : 0 < 4 * L * ρ ^ 2)).mpr
      nlinarith [hid]
  have hsum : (1 / 4 : ℝ) ^ (Nat.find hex) ≤
      ∑ h ∈ range (H + 1), if ρ < (2 : ℝ) ^ h / L then (1 / 4 : ℝ) ^ h else 0 := by
    have h := Finset.single_le_sum (s := range (H + 1))
      (f := fun h => if ρ < (2 : ℝ) ^ h / L then (1 / 4 : ℝ) ^ h else 0)
      (fun h _ => by split_ifs <;> positivity) (show Nat.find hex ∈ range (H + 1) by
        simpa only [mem_range] using Nat.lt_succ_of_le hle)
    simpa only [if_pos hh] using h
  exact hmain.trans (mul_le_mul_of_nonneg_left hsum hL.le)

theorem dyadic_kernel_sum {A L B : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {I : Type*} (S : Finset I) (ρ K : I → ℝ)
    (hK : ∀ i ∈ S, K i ≤ L)
    (hdec : ∀ i ∈ S, 0 < ρ i → K i ≤ 1 / (4 * L * (ρ i) ^ 2))
    (hcount : ∀ δ : ℝ, 0 < δ → ((S.filter (fun i => ρ i < δ)).card : ℝ) ≤ A * δ + B)
    (H : ℕ) (hH : ∀ i ∈ S, ρ i < (2 : ℝ) ^ H / L) :
    (∑ i ∈ S, K i) ≤ 2 * A + 2 * L * B := by
  classical
  have hp (i : I) (hi : i ∈ S) := dyadic_kernel_point hL (hK i hi) (hdec i hi) H (hH i hi)
  have hhalf := sum_geometric_two_le (H + 1)
  have hquarter : (∑ h ∈ range (H + 1), (1 / 4 : ℝ) ^ h) ≤ 2 := by
    apply le_trans (sum_le_sum fun h _ => pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) h) hhalf
  calc
    _ ≤ ∑ i ∈ S, L * ∑ h ∈ range (H + 1),
        if ρ i < (2 : ℝ) ^ h / L then (1 / 4 : ℝ) ^ h else 0 := sum_le_sum hp
    _ = L * ∑ h ∈ range (H + 1), (1 / 4 : ℝ) ^ h *
        ((S.filter (fun i => ρ i < (2 : ℝ) ^ h / L)).card : ℝ) := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro h _
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ L * ∑ h ∈ range (H + 1), (1 / 4 : ℝ) ^ h * (A * ((2 : ℝ) ^ h / L) + B) := by
      apply mul_le_mul_of_nonneg_left _ hL.le
      apply sum_le_sum
      intro h _
      exact mul_le_mul_of_nonneg_left (hcount _ (by positivity)) (by positivity)
    _ = L * ((A / L) * ∑ h ∈ range (H + 1), (1 / 2 : ℝ) ^ h +
        B * ∑ h ∈ range (H + 1), (1 / 4 : ℝ) ^ h) := by
      congr 1
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro h _
      have hp : (1 / 4 : ℝ) ^ h * (2 : ℝ) ^ h = (1 / 2 : ℝ) ^ h := by
        rw [← mul_pow]
        norm_num
      rw [mul_add]
      calc
        _ = (A / L) * ((1 / 4 : ℝ) ^ h * (2 : ℝ) ^ h) + B * (1 / 4 : ℝ) ^ h := by ring
        _ = _ := by rw [hp]
    _ ≤ L * ((A / L) * 2 + B * 2) := by
      apply mul_le_mul_of_nonneg_left _ hL.le
      exact add_le_add (mul_le_mul_of_nonneg_left hhalf (div_nonneg hA hL.le))
        (mul_le_mul_of_nonneg_left hquarter hB)
    _ = _ := by field_simp

#print axioms dyadic_kernel_point
#print axioms dyadic_kernel_sum

end LambertDigits.Primes.ShortSums
