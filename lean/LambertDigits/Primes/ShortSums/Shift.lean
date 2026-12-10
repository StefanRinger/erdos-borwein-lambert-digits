import LambertDigits.Primes.ShortSums.FiniteAbel
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! # Finite shift and its two boundary pieces -/

noncomputable section
open Finset Complex
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

/-- Exact boundary identity, even when the boundary intervals overlap. -/
theorem sum_range_shift_sub (z : ℕ → ℂ) (m h : ℕ) :
    (∑ i ∈ range m, z (h + i)) - (∑ i ∈ range m, z i) =
      (∑ i ∈ range h, z (m + i)) - (∑ i ∈ range h, z i) := by
  have hcomm : (∑ i ∈ range m, z i) + (∑ i ∈ range h, z (m + i)) =
      (∑ i ∈ range h, z i) + (∑ i ∈ range m, z (h + i)) := by
    rw [← Finset.sum_range_add, ← Finset.sum_range_add, Nat.add_comm m h]
  linear_combination -hcomm

theorem norm_sum_range_shift_sub_le (z : ℕ → ℂ) (m h : ℕ)
    (hz : ∀ n : ℕ, ‖z n‖ ≤ 1) :
    ‖(∑ i ∈ range m, z (h + i)) - (∑ i ∈ range m, z i)‖ ≤ 2 * (h : ℝ) := by
  have hsum (a : ℕ) : ‖∑ i ∈ range h, z (a + i)‖ ≤ (h : ℝ) := by
    calc
      ‖∑ i ∈ range h, z (a + i)‖ ≤ ∑ i ∈ range h, ‖z (a + i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range h, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hz (a + i))
      _ = (h : ℝ) := by simp
  rw [sum_range_shift_sub]
  refine (norm_sub_le _ _).trans ?_
  have h0 := hsum 0
  simp only [zero_add] at h0
  linarith [hsum m]

/-- An integer shift costs at most twice its length. -/
theorem norm_sum_Ioc_shift_sub_le (z : ℕ → ℂ) (N R h : ℕ)
    (hz : ∀ n : ℕ, ‖z n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Ioc N R, z (n + h)) - (∑ n ∈ Finset.Ioc N R, z n)‖ ≤
      2 * (h : ℝ) := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_add_right]
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    norm_sum_range_shift_sub_le (fun n => z (N + 1 + n)) (R - N) h
      (fun n => hz (N + 1 + n))

/-- A finite average preserves a common error bound. -/
theorem norm_average_sub_le {ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (F : ι → ℂ) (z : ℂ) (B : ℝ)
    (hF : ∀ i ∈ K, ‖F i - z‖ ≤ B) :
    ‖(∑ i ∈ K, F i) / (K.card : ℂ) - z‖ ≤ B := by
  have hcardR : (0 : ℝ) < K.card := by exact_mod_cast hK.card_pos
  have hcardC : (K.card : ℂ) ≠ 0 := by exact_mod_cast hK.card_pos.ne'
  have hid : (∑ i ∈ K, F i) / (K.card : ℂ) - z =
      (∑ i ∈ K, (F i - z)) / (K.card : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div]
    field_simp
  rw [hid, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hcardR).mpr
  calc
    ‖∑ i ∈ K, (F i - z)‖ ≤ ∑ i ∈ K, ‖F i - z‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ K, B := Finset.sum_le_sum hF
    _ = B * (K.card : ℝ) := by simp [mul_comm]

/-- Finite averaging over arbitrarily indexed integer shifts.
Repeated shifts retain their multiplicities. -/
theorem norm_average_shift_sub_le {ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (h : ι → ℕ) (z : ℕ → ℂ) (N R : ℕ) {H : ℝ}
    (hh : ∀ i ∈ K, (h i : ℝ) ≤ H) (hz : ∀ n : ℕ, ‖z n‖ ≤ 1) :
    ‖(∑ i ∈ K, ∑ n ∈ Finset.Ioc N R, z (n + h i)) / (K.card : ℂ) -
      (∑ n ∈ Finset.Ioc N R, z n)‖ ≤ 2 * H := by
  apply norm_average_sub_le K hK
  intro i hi
  exact (norm_sum_Ioc_shift_sub_le z N R (h i) hz).trans (by linarith [hh i hi])

theorem norm_sum_le_average_shift_add {ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (h : ι → ℕ) (z : ℕ → ℂ) (N R : ℕ) {H : ℝ}
    (hh : ∀ i ∈ K, (h i : ℝ) ≤ H) (hz : ∀ n : ℕ, ‖z n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Ioc N R, z n‖ ≤
      ‖(∑ i ∈ K, ∑ n ∈ Finset.Ioc N R, z (n + h i)) / (K.card : ℂ)‖ + 2 * H := by
  have hd := norm_average_shift_sub_le K hK h z N R hh hz
  have hn := norm_le_norm_sub_add (∑ n ∈ Finset.Ioc N R, z n)
    ((∑ i ∈ K, ∑ n ∈ Finset.Ioc N R, z (n + h i)) / (K.card : ℂ))
  rw [norm_sub_rev] at hn
  linarith

theorem norm_average_sub_average_le {ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (F G : ι → ℂ) (B : ℝ) (hFG : ∀ i ∈ K, ‖F i - G i‖ ≤ B) :
    ‖(∑ i ∈ K, F i) / (K.card : ℂ) - (∑ i ∈ K, G i) / (K.card : ℂ)‖ ≤ B := by
  have h := norm_average_sub_le K hK (fun i => F i - G i) 0 B
    (by simpa only [sub_zero] using hFG)
  simpa only [sub_zero, Finset.sum_sub_distrib, sub_div] using h

/-- Abstract shift and model reduction. The model error is paid
after averaging and therefore gains no factor for the number of shifts. -/
theorem norm_sum_le_shift_model {ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (h : ι → ℕ) (z : ℕ → ℂ) (G : ι → ℕ → ℂ) (N R : ℕ) {H E : ℝ}
    (hh : ∀ i ∈ K, (h i : ℝ) ≤ H) (hz : ∀ n : ℕ, ‖z n‖ ≤ 1)
    (hG : ∀ i ∈ K, ‖(∑ n ∈ Finset.Ioc N R, z (n + h i)) -
      (∑ n ∈ Finset.Ioc N R, G i n)‖ ≤ E) :
    ‖∑ n ∈ Finset.Ioc N R, z n‖ ≤
      ‖(∑ i ∈ K, ∑ n ∈ Finset.Ioc N R, G i n) / (K.card : ℂ)‖ + E + 2 * H := by
  have hs := norm_sum_le_average_shift_add K hK h z N R hh hz
  have hd := norm_average_sub_average_le K hK
    (fun i => ∑ n ∈ Finset.Ioc N R, z (n + h i))
    (fun i => ∑ n ∈ Finset.Ioc N R, G i n) E hG
  have hn := norm_le_norm_sub_add
    ((∑ i ∈ K, ∑ n ∈ Finset.Ioc N R, z (n + h i)) / (K.card : ℂ))
    ((∑ i ∈ K, ∑ n ∈ Finset.Ioc N R, G i n) / (K.card : ℂ))
  linarith

#print axioms sum_range_shift_sub
#print axioms norm_sum_range_shift_sub_le
#print axioms norm_sum_Ioc_shift_sub_le
#print axioms norm_average_sub_le
#print axioms norm_sum_le_average_shift_add
#print axioms norm_sum_le_shift_model

end LambertDigits.Primes.ShortSums
