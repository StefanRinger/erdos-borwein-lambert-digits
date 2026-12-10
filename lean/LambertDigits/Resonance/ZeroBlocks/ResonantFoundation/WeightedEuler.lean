import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.WeightedPrimeTails
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# A weighted finite Euler bound for actual divisibility marks

The expansion is exact. Each square-free divisor term is then bounded by
the genuine weighted floor count. The small-divisor weight remains attached
throughout; the estimate does not replace it by an independence assumption.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def primeDivisibilityMark (P : Finset ℕ) (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∏ p ∈ P, if p ∣ m then 1 + x p else 1

theorem primeDivisibilityMark_expansion (P : Finset ℕ) (x : ℕ → ℝ)
    (hP : ∀ p ∈ P, Nat.Prime p) (m : ℕ) :
    primeDivisibilityMark P x m =
      ∑ D ∈ P.powerset, (∏ p ∈ D, x p) * (if primeProduct D ∣ m then 1 else 0) := by
  unfold primeDivisibilityMark
  calc
    _ = ∏ p ∈ P, ((if p ∣ m then x p else 0) + 1) := by
      apply prod_congr rfl
      intro p hp
      split_ifs <;> ring
    _ = ∑ D ∈ P.powerset,
        (∏ p ∈ D, if p ∣ m then x p else 0) * ∏ _p ∈ P \ D, (1 : ℝ) := prod_add _ _ _
    _ = _ := by
      simp only [prod_const_one, mul_one, prod_ite_zero]
      apply sum_congr rfl
      intro D hD
      have hDP := mem_powerset.mp hD
      have hiff := primeProduct_dvd_iff (fun p hp => hP p (hDP hp)) m
      by_cases hdiv : primeProduct D ∣ m
      · simp only [if_pos hdiv, if_pos (hiff.mp hdiv), mul_one]
      · simp only [if_neg hdiv, if_neg (fun h => hdiv (hiff.mpr h)), mul_zero]

theorem sum_primeDivisibilityMark_expansion (P : Finset ℕ) (x : ℕ → ℝ)
    (hP : ∀ p ∈ P, Nat.Prime p) (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ m ∈ S, w m * primeDivisibilityMark P x m) =
      ∑ D ∈ P.powerset, (∏ p ∈ D, x p) *
        ∑ m ∈ S.filter (fun m => primeProduct D ∣ m), w m := by
  simp_rw [primeDivisibilityMark_expansion P x hP, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  rw [sum_filter]
  apply sum_congr rfl
  intro m hm
  split_ifs <;> ring

theorem weighted_primeDivisibilityMark_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hd : ∀ i ∈ I, 0 < d i) (P : Finset ℕ) (x : ℕ → ℝ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hx : ∀ p ∈ P, 0 ≤ x p)
    (hcop : ∀ p ∈ P, ∀ i ∈ I, Nat.Coprime p (d i)) (X : ℕ) :
    (∑ m ∈ Ioc 0 X, (1 + divisorWeight I d c m) * primeDivisibilityMark P x m) ≤
      (X : ℝ) * (1 + divisorWeightMass I d c) * ∏ p ∈ P, (1 + x p / (p : ℝ)) := by
  rw [sum_primeDivisibilityMark_expansion P x hP]
  calc
    _ ≤ ∑ D ∈ P.powerset, (∏ p ∈ D, x p) *
        ((X : ℝ) / primeProduct D * (1 + divisorWeightMass I d c)) := by
      apply sum_le_sum
      intro D hD
      have hDP := mem_powerset.mp hD
      have hw := weighted_multiples_le (X := X) I d c hc (primeProduct_pos hP hDP) hd
        (fun i hi => Nat.coprime_prod_left_iff.mpr (fun p hp => hcop p (hDP hp) i hi))
      exact mul_le_mul_of_nonneg_left hw (prod_nonneg (fun p hp => hx p (hDP hp)))
    _ = (X : ℝ) * (1 + divisorWeightMass I d c) *
        ∑ D ∈ P.powerset, ∏ p ∈ D, (x p / (p : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro D hD
      rw [prod_div_distrib]
      simp only [primeProduct, Nat.cast_prod]
      ring
    _ = _ := by
      congr 1
      have hprod := prod_add (fun p => x p / (p : ℝ)) (fun _p => (1 : ℝ)) P
      simpa only [prod_const_one, mul_one, add_comm] using hprod.symm

end LambertDigits.Digits.Foundation.Resonant
