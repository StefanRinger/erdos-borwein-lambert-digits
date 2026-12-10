import LambertDigits.Foundations.Entropy.RoughnessMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# The sharp rough-chain second moment of Lemma2.8

The coefficients in the expansion are nonnegative. The proof counts congruent
pairs directly; this gives the paper's K*rho variance bound without an integral
comparison. No independence between different positions is assumed.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Foundations.Entropy.Roughness

def rho (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-1/(p : ℝ))

def chainsWeight (P S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (1 : ℝ)/p) * ∏ p ∈ P \ S, (1-2/(p : ℝ))

def chainsPair (P : Finset ℕ) (i j : ℕ) : ℝ :=
  ∏ p ∈ P, (1-(if Nat.ModEq p i j then (1 : ℝ) else 2)/(p : ℝ))

theorem rho_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : 0 < rho P := by
  apply prod_pos
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP p hp).one_lt
  have h := (div_lt_one hp0).mpr hp1
  linarith

theorem chains_weight_nonneg (P S : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 ≤ chainsWeight P S := by
  apply mul_nonneg (prod_nonneg fun _ _ => by positivity)
  apply prod_nonneg
  intro p hp
  have hpP := (mem_sdiff.mp hp).1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hpP).pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hpP).two_le
  have h := (div_le_one hp0).mpr hp2
  linarith

theorem chains_weight_sum (P : Finset ℕ) :
    ∑ S ∈ P.powerset, chainsWeight P S = rho P := by
  unfold chainsWeight rho
  rw [← prod_add]
  apply prod_congr rfl
  intro p _
  ring

theorem chains_weight_split (P S : Finset ℕ) :
    chainsWeight P S / (∏ p ∈ S, p : ℕ) =
      (∏ p ∈ S, (1 : ℝ)/(p : ℝ)^2) * ∏ p ∈ P \ S, (1-2/(p : ℝ)) := by
  unfold chainsWeight
  rw [Nat.cast_prod]
  calc
    _ = ((∏ p ∈ S, (1 : ℝ)/p) / ∏ p ∈ S, (p : ℝ)) *
          ∏ p ∈ P \ S, (1-2/(p : ℝ)) := by ring
    _ = _ := by
      rw [← prod_div_distrib]
      congr 1
      apply prod_congr rfl
      intro p _
      rw [div_div, pow_two]

theorem chains_weight_quotient_sum (P : Finset ℕ) :
    ∑ S ∈ P.powerset, chainsWeight P S / (∏ p ∈ S, p : ℕ) = (rho P)^2 := by
  simp_rw [chains_weight_split]
  rw [← prod_add]
  unfold rho
  rw [← prod_pow]
  apply prod_congr rfl
  intro p _
  simp only [one_div, inv_pow]
  ring

theorem chains_pair_expansion (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (i j : ℕ) :
    chainsPair P i j = ∑ S ∈ P.powerset,
      chainsWeight P S * if Nat.ModEq (∏ p ∈ S, p) i j then 1 else 0 := by
  have hlocal (p : ℕ) :
      1-(if Nat.ModEq p i j then (1 : ℝ) else 2)/(p : ℝ) =
        (if Nat.ModEq p i j then (1 : ℝ)/p else 0)+(1-2/(p : ℝ)) := by
    split_ifs <;> ring
  unfold chainsPair
  simp_rw [hlocal]
  rw [prod_add]
  apply sum_congr rfl
  intro S hS
  have hsub : S ⊆ P := mem_powerset.mp hS
  have hpair : Set.Pairwise (↑S : Set ℕ) Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hP p (hsub hp)) (hP q (hsub hq))).mpr hpq
  rw [prod_ite_zero]
  have heq := modEq_finset_prod_iff S (fun p => p) hpair i j
  by_cases hh : Nat.ModEq (∏ p ∈ S, p) i j
  · have hall := heq.mp hh
    rw [if_pos hall, if_pos hh]
    simp only [chainsWeight, mul_one]
  · have hnot : ¬ ∀ p ∈ S, Nat.ModEq p i j := fun hall => hh (heq.mpr hall)
    rw [if_neg hnot, if_neg hh]
    simp only [zero_mul, mul_zero]

theorem congruence_row_bound (K q i : ℕ) (hq : 0 < q) :
    (∑ j ∈ range K, if Nat.ModEq q i j then (1 : ℝ) else 0) ≤
      (K : ℝ)/q+1 := by
  have hc := Nat.count_modEq_card K hq i
  rw [Nat.count_eq_card_filter_range] at hc
  have hnat : ((range K).filter fun j => Nat.ModEq q j i).card ≤ K/q+1 := by
    rw [hc]
    split_ifs <;> omega
  calc
    _ = (((range K).filter fun j => Nat.ModEq q j i).card : ℝ) := by
      simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      apply sum_congr rfl
      intro j _
      by_cases h : Nat.ModEq q i j
      · simp [h, h.symm]
      · have hn : ¬ Nat.ModEq q j i := fun hh => h hh.symm
        simp [h, hn]
    _ ≤ ((K/q : ℕ) : ℝ)+1 := by exact_mod_cast hnat
    _ ≤ _ := by
      have hh : ((K/q : ℕ) : ℝ) ≤ (K : ℝ)/(q : ℝ) := Nat.cast_div_le
      linarith

theorem congruence_pairs_bound (K q : ℕ) (hq : 0 < q) :
    (∑ i ∈ range K, ∑ j ∈ range K,
      if Nat.ModEq q i j then (1 : ℝ) else 0) ≤ (K : ℝ)^2/q+K := by
  calc
    _ ≤ ∑ _i ∈ range K, ((K : ℝ)/q+1) :=
      sum_le_sum fun i _ => congruence_row_bound K q i hq
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

theorem chains_pair_sum_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (K : ℕ) :
    (∑ i ∈ range K, ∑ j ∈ range K, chainsPair P i j) ≤
      (K : ℝ)^2 * (rho P)^2 + K*rho P := by
  have hexpand : (∑ i ∈ range K, ∑ j ∈ range K, chainsPair P i j) =
      ∑ S ∈ P.powerset, chainsWeight P S *
        (∑ i ∈ range K, ∑ j ∈ range K,
          if Nat.ModEq (∏ p ∈ S, p) i j then (1 : ℝ) else 0) := by
    simp_rw [chains_pair_expansion P hP]
    simp_rw [sum_comm (s := range K) (t := P.powerset)]
    apply sum_congr rfl
    intro S _
    simp only [mul_sum]
  calc
    _ = _ := hexpand
    _ ≤ ∑ S ∈ P.powerset, chainsWeight P S *
        ((K : ℝ)^2/(∏ p ∈ S, p : ℕ)+K) := by
      apply sum_le_sum
      intro S hS
      apply mul_le_mul_of_nonneg_left _ (chains_weight_nonneg P S hP)
      exact congruence_pairs_bound K _
        (prod_pos fun p hp => (hP p ((mem_powerset.mp hS) hp)).pos)
    _ = (K : ℝ)^2 * (∑ S ∈ P.powerset,
        chainsWeight P S/(∏ p ∈ S, p : ℕ)) + K*(∑ S ∈ P.powerset, chainsWeight P S) := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    _ = _ := by rw [chains_weight_sum, chains_weight_quotient_sum]

/-- Sharp second moment for literal rough sites in a complete residue sample. -/
theorem chain_second_moment {Q : ℕ} (hQ : 0 < Q) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ Q) (K : ℕ) :
    (∑ n ∈ range Q, (roughProgressionCount P (range K) 1 n : ℝ)^2)/(Q : ℝ) ≤
      (K : ℝ)^2 * (rho P)^2 + K*rho P := by
  rw [secondMoment_roughProgressionCount hQ P (range K) hP hprod 1]
  simp only [one_mul]
  exact chains_pair_sum_bound P hP K

/-- Exact mean; together with the preceding bound this gives Var<=K*rho. -/
theorem chain_expectation {Q : ℕ} (hQ : 0 < Q) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ Q) (K : ℕ) :
    (∑ n ∈ range Q, (roughProgressionCount P (range K) 1 n : ℝ))/(Q : ℝ) =
      K*rho P := by
  simpa [rho] using mean_roughProgressionCount hQ P (range K) hP hprod 1

/-- The variance bound of the paper, with literal empirical centering. -/
theorem chain_variance {Q : ℕ} (hQ : 0 < Q) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ Q) (K : ℕ) :
    (∑ n ∈ range Q, ((roughProgressionCount P (range K) 1 n : ℝ)-K*rho P)^2)/(Q : ℝ) ≤
      K*rho P := by
  let X : ℕ → ℝ := fun n => roughProgressionCount P (range K) 1 n
  let m : ℝ := K*rho P
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hm : (∑ n ∈ range Q, X n)/(Q : ℝ) = m := chain_expectation hQ P hP hprod K
  have h2 : (∑ n ∈ range Q, (X n)^2)/(Q : ℝ) ≤ m^2+m := by
    have hh := chain_second_moment hQ P hP hprod K
    dsimp only [m]
    simpa only [mul_pow] using hh
  have heq : (∑ n ∈ range Q, (X n-m)^2)/(Q : ℝ) =
      (∑ n ∈ range Q, (X n)^2)/(Q : ℝ) - 2*m*((∑ n ∈ range Q, X n)/(Q : ℝ)) + m^2 := by
    have hs : (∑ n ∈ range Q, (X n-m)^2) =
        (∑ n ∈ range Q, (X n)^2)-2*m*(∑ n ∈ range Q, X n)+(Q : ℝ)*m^2 := by
      calc
        _ = ∑ n ∈ range Q, ((X n)^2-2*m*X n+m^2) :=
          sum_congr rfl fun _ _ => by ring
        _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
          simp only [sum_const, card_range, nsmul_eq_mul]
    rw [hs]
    field_simp [hQ0]
    <;> ring
  change (∑ n ∈ range Q, (X n-m)^2)/(Q : ℝ) ≤ m
  rw [heq, hm]
  linarith

/-- Finite Chebyshev, used with the centered rough-chain variance. -/
theorem empirical_lower_tail_bound {Q : ℕ} (hQ : 0 < Q)
    (X : ℕ → ℝ) (m delta v : ℝ) (hdelta : 0 < delta)
    (hv : (∑ n ∈ range Q, (X n-m)^2)/(Q : ℝ) ≤ v) :
    (((range Q).filter fun n => X n ≤ m-delta).card : ℝ)/(Q : ℝ) ≤ v/delta^2 := by
  let S := (range Q).filter fun n => X n ≤ m-delta
  have hsum : delta^2*(S.card : ℝ) ≤ ∑ n ∈ range Q, (X n-m)^2 := by
    calc
      _ = ∑ _n ∈ S, delta^2 := by simp only [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ n ∈ S, (X n-m)^2 := by
        apply sum_le_sum
        intro n hn
        have hn' : delta ≤ m-X n := by have hh := (mem_filter.mp hn).2; linarith
        nlinarith [mul_self_le_mul_self hdelta.le hn']
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hvar := (div_le_iff₀ hQ0).mp hv
  have hdelta2 : 0 < delta^2 := sq_pos_of_pos hdelta
  apply (div_le_div_iff₀ hQ0 hdelta2).mpr
  change (S.card : ℝ)*delta^2 ≤ v*(Q : ℝ)
  nlinarith

/-- The two explicit paper constants for the actual uniform cofactor sample. -/
theorem chain_no_site {Q : ℕ} (hQ : 0 < Q) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ Q)
    {K : ℕ} (hK : 0 < K) :
    (((range Q).filter fun n => roughProgressionCount P (range K) 1 n = 0).card : ℝ)/(Q : ℝ) ≤
      1/((K : ℝ)*rho P) := by
  let X : ℕ → ℝ := fun n => roughProgressionCount P (range K) 1 n
  let m : ℝ := K*rho P
  have hm : 0 < m := mul_pos (by exact_mod_cast hK) (rho_pos P hP)
  have hh := empirical_lower_tail_bound hQ X m m m hm (chain_variance hQ P hP hprod K)
  have hf : (range Q).filter (fun n => X n ≤ m-m) =
      (range Q).filter (fun n => roughProgressionCount P (range K) 1 n = 0) := by
    ext n
    simp only [mem_filter, sub_self, X, Nat.cast_nonpos, Nat.le_zero]
  rw [hf] at hh
  calc
    _ ≤ m/m^2 := hh
    _ = 1/m := by field_simp [hm.ne']
    _ = _ := rfl

theorem chain_few_positions {Q : ℕ} (hQ : 0 < Q) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ Q)
    {K : ℕ} (hK : 0 < K) :
    (((range Q).filter fun n => (roughProgressionCount P (range K) 1 n : ℝ) <
      (3/5 : ℝ)*((K : ℝ)*rho P)).card : ℝ)/(Q : ℝ) ≤
      7/((K : ℝ)*rho P) := by
  let X : ℕ → ℝ := fun n => roughProgressionCount P (range K) 1 n
  let m : ℝ := K*rho P
  have hm : 0 < m := mul_pos (by exact_mod_cast hK) (rho_pos P hP)
  have hd : 0 < (2/5 : ℝ)*m := mul_pos (by norm_num) hm
  have hh := empirical_lower_tail_bound hQ X m ((2/5)*m) m hd (chain_variance hQ P hP hprod K)
  have hsub : (range Q).filter (fun n => X n < (3/5 : ℝ)*m) ⊆
      (range Q).filter (fun n => X n ≤ m-(2/5)*m) := by
    intro n hn
    obtain ⟨hnQ, hnX⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hnQ, by linarith⟩
  have hQr : (0 : ℝ) ≤ Q := by positivity
  calc
    _ ≤ (((range Q).filter fun n => X n ≤ m-(2/5)*m).card : ℝ)/(Q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) hQr
    _ ≤ m/((2/5)*m)^2 := hh
    _ ≤ 7/m := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hd) hm).mpr
      nlinarith [sq_nonneg m]
    _ = _ := rfl

#print axioms chain_variance
#print axioms chain_no_site
#print axioms chain_few_positions

#print axioms chains_pair_expansion
#print axioms chains_pair_sum_bound
#print axioms chain_second_moment
#print axioms chain_expectation

end LambertDigits.Foundations.Entropy.Roughness
