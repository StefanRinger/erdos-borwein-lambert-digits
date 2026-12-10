import LambertDigits.Primes.ShortSums.ShortSumsFactors
import LambertDigits.Primes.ShortSums.ShortSumsQuotients
import Mathlib.Algebra.BigOperators.Intervals

/-! # Product gain from the explicitly chosen middle degrees -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

def meanFinDegrees (Λ : ℝ) (k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j => j.val + 1 ∈ meanDegrees Λ

theorem mean_fin_degrees_card {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    (meanFinDegrees Λ (shortSumsDegree Λ)).card = Nat.floor Λ := by
  rw [← mean_degrees_card]
  apply Finset.card_bij (fun j _ => j.val + 1)
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro i _ j _ hij
    apply Fin.ext
    omega
  · intro j hj
    have hbounds := Finset.mem_Icc.mp (mean_degrees_subset hΛ hj)
    let i : Fin (shortSumsDegree Λ) := ⟨j - 1, by omega⟩
    refine ⟨i, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [i, Nat.sub_add_cancel hbounds.1] using hj
    · exact Nat.sub_add_cancel hbounds.1

theorem sum_fin_positive_degrees (k : ℕ) :
    (∑ j : Fin k, (j.val + 1)) = k * (k + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => j + 1) k]
  have heq := Finset.sum_range_succ' (fun j : ℕ => j) k
  simp only [add_zero] at heq
  rw [← heq, Finset.sum_range_id]
  simp only [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k]

theorem prod_fin_degree_powers (a : ℝ) (k : ℕ) :
    (∏ j : Fin k, a ^ (j.val + 1)) = a ^ (k * (k + 1) / 2) := by
  rw [Finset.prod_pow_eq_pow_sum, sum_fin_positive_degrees]

theorem product_gain_from_subset {I : Type*} [Fintype I]
    (S : Finset I) (W B A : I → ℝ) (P : ℝ)
    (hW : ∀ i, 0 ≤ W i) (hB : ∀ i, 0 ≤ B i)
    (hA : ∀ i, 1 ≤ A i)
    (hwhole : ∀ i, W i ≤ B i)
    (hselected : ∀ i ∈ S, W i ≤ B i * A i * P) :
    (∏ i, W i) ≤ (∏ i, B i) * (∏ i, A i) * P ^ S.card := by
  classical
  have hpoint (i : I) : W i ≤ B i * A i * (if i ∈ S then P else 1) := by
    by_cases hi : i ∈ S
    · simpa only [if_pos hi] using hselected i hi
    · rw [if_neg hi, mul_one]
      exact (hwhole i).trans (le_mul_of_one_le_right (hB i) (hA i))
  calc
    (∏ i, W i) ≤ ∏ i, B i * A i * (if i ∈ S then P else 1) :=
      Finset.prod_le_prod₀ (fun i _ => hW i) (fun i _ => hpoint i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_ite_mem_eq, Finset.prod_const]

theorem mean_fin_degrees_power_gain {N Λ : ℝ} (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) :
    (N ^ (-(2 / 5 : ℝ) * Λ)) ^ (meanFinDegrees Λ (shortSumsDegree Λ)).card ≤
      N ^ (-(Λ ^ (2 : ℕ)) / 5) := by
  have hN0 : 0 ≤ N := by linarith
  rw [mean_fin_degrees_card hΛ, ← Real.rpow_natCast,
    ← Real.rpow_mul hN0]
  apply Real.rpow_le_rpow_of_exponent_le hN
  have hcount := floor_ge_half hΛ
  have hh := mul_le_mul_of_nonneg_left hcount (show 0 ≤ Λ by linarith)
  nlinarith

#print axioms mean_fin_degrees_card
#print axioms product_gain_from_subset
#print axioms mean_fin_degrees_power_gain

theorem korobov_factors_product_taylor_bound {N v Λ : ℝ} {m r s : ℕ}
    (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (hm1 : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hvm : N ≤ v) (hvM : v ≤ 3 * N)
    (hm : N ^ (2 / 5 : ℝ) / 2 ≤ m) :
    (∏ j : Fin (shortSumsDegree Λ),
      korobovFactor m r s (taylorGamma (shortSumsDegree Λ) (N ^ Λ) v) j) ≤
      (2 * (s : ℝ)) ^ shortSumsDegree Λ *
        (m : ℝ) ^ (shortSumsDegree Λ * (shortSumsDegree Λ + 1) / 2) *
        (64 * (shortSumsDegree Λ : ℝ)) ^ shortSumsDegree Λ *
        (16 : ℝ) ^ (shortSumsDegree Λ * (shortSumsDegree Λ + 1) / 2) *
        N ^ (-(Λ ^ (2 : ℕ)) / 5) := by
  let k := shortSumsDegree Λ
  let W : Fin k → ℝ := korobovFactor m r s (taylorGamma k (N ^ Λ) v)
  let B : Fin k → ℝ := fun j => 2 * (s : ℝ) * (m : ℝ) ^ (j.val + 1)
  let A : Fin k → ℝ := fun j => 64 * (k : ℝ) * (16 : ℝ) ^ (j.val + 1)
  let P := N ^ (-(2 / 5 : ℝ) * Λ)
  have hN0 : 0 < N := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le hN0 hvm
  have hk5 : 5 ≤ k := (short_sums_degree_bounds hΛ).1
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hA (j : Fin k) : 1 ≤ A j := by
    have h64 : (1 : ℝ) ≤ 64 * (k : ℝ) := by linarith
    exact h64.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16)))
  have hsel (j : Fin k) (hj : j ∈ meanFinDegrees Λ k) : W j ≤ B j * A j * P := by
    have hjm : j.val + 1 ∈ meanDegrees Λ := (Finset.mem_filter.mp hj).2
    have hW := korobov_factor_taylor_le_elementary hm1 hr hs
      (Real.rpow_pos_of_pos hN0 Λ) hv0 j
    have hQ := short_sums_elementary_middle_le hN hΛ hvm hvM hm hjm
    have hQ' := mul_le_mul_of_nonneg_left hQ
      (show 0 ≤ 2 * (s : ℝ) * (m : ℝ) ^ (j.val + 1) by positivity)
    have hd : (((j.val + 1 : ℕ) : ℝ)) ≤ k := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    apply (hW.trans hQ').trans
    dsimp only [B, A, P]
    have hh := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 64 * (16 : ℝ) ^ (j.val + 1) * N ^ (-(2 / 5 : ℝ) * Λ) by positivity)
    have hh' := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 2 * (s : ℝ) * (m : ℝ) ^ (j.val + 1) by positivity)
    convert hh' using 1 <;> ring
  have hprod := product_gain_from_subset (meanFinDegrees Λ k) W B A P
    (fun j => short_sums_korobov_factor_nonneg m r s _ j) (fun _ => by dsimp [B]; positivity)
    hA (fun j => korobov_factor_le_trivial m r s _ j) hsel
  have hBprod : (∏ j : Fin k, B j) = (2 * (s : ℝ)) ^ k *
      (m : ℝ) ^ (k * (k + 1) / 2) := by
    simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prod_fin_degree_powers, mul_pow]
  have hAprod : (∏ j : Fin k, A j) = (64 * (k : ℝ)) ^ k *
      (16 : ℝ) ^ (k * (k + 1) / 2) := by
    simp only [A, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prod_fin_degree_powers, mul_pow]
  rw [hBprod, hAprod] at hprod
  have hgain := mean_fin_degrees_power_gain hN hΛ
  apply hprod.trans
  have hh := mul_le_mul_of_nonneg_left hgain
    (show 0 ≤ ((2 * (s : ℝ)) ^ k * (m : ℝ) ^ (k * (k + 1) / 2)) *
      ((64 * (k : ℝ)) ^ k * (16 : ℝ) ^ (k * (k + 1) / 2)) by positivity)
  convert hh using 1 <;> ring

#print axioms korobov_factors_product_taylor_bound

end LambertDigits.Primes.ShortSums
