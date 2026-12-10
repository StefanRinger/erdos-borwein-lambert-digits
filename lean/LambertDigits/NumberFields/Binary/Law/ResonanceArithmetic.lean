import LambertDigits.NumberFields.Binary.LawFoundations
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Actual exponents and marks when splitting off a rough part

The identities retain every exceptional zero valuation. The rough quotient
is squarefree at all primes, not only the active ones. Its ordinary simple
prime factors change only E.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law
namespace PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

def initialExponent : ℕ := ∑ p ∈ d.factors.S₀, d.e p 0

def activeOmega (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors.filter (fun p => p ∈ d.factors.P₀), d.factors.primeMultiplier p

/-- Support-sum version, proved without subtraction in the exponent. -/
theorem exponent_eq_finsupp_direct (n : ℕ) :
    d.exponent n = (∑ p ∈ d.factors.S₀, d.e p (n.factorization p)) +
      n.factorization.sum (fun p v => if p ∈ d.factors.S₀ then 0 else d.e p v) := by
  unfold PartiallyActiveData.exponent Finsupp.sum
  congr 1
  rw [show n.factorization.support \ d.factors.S₀ =
    n.factorization.support.filter (fun p => p ∉ d.factors.S₀) from (by ext p; simp), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : p ∈ d.factors.S₀ <;> simp [h]

theorem unitMark_eq_finsupp (n : ℕ) :
    d.unitMark n = (∏ p ∈ d.factors.S₀, d.u p (n.factorization p)) *
      n.factorization.prod (fun p v => if p ∈ d.factors.S₀ then 1 else d.u p v) := by
  unfold PartiallyActiveData.unitMark Finsupp.prod
  congr 1
  rw [show n.factorization.support \ d.factors.S₀ =
    n.factorization.support.filter (fun p => p ∉ d.factors.S₀) from (by ext p; simp), Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h : p ∈ d.factors.S₀ <;> simp [h]

@[simp] theorem exponent_one : d.exponent 1 = d.initialExponent := by
  simp [PartiallyActiveData.exponent, initialExponent]

/-- Exceptional zero valuations contribute one fixed offset under coprime
multiplication. This is the correct identity even when E(n)<E(1). -/
theorem exponent_mul_add_initial {m n : ℕ} (hcop : m.Coprime n) :
    d.exponent (m * n) + d.initialExponent = d.exponent m + d.exponent n := by
  have hdis : Disjoint m.factorization.support n.factorization.support :=
    hcop.disjoint_primeFactors
  have hlocal (p : ℕ) :
      d.e p (m.factorization p + n.factorization p) + d.e p 0 =
        d.e p (m.factorization p) + d.e p (n.factorization p) := by
    by_cases hm : m.factorization p = 0
    · simp [hm, Nat.add_comm]
    · have hn : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
        (fun hpn => Finset.disjoint_left.mp hdis (Finsupp.mem_support_iff.mpr hm) hpn)
      simp [hn]
  have hS : (∑ p ∈ d.factors.S₀,
      d.e p (m.factorization p + n.factorization p)) + d.initialExponent =
      (∑ p ∈ d.factors.S₀, d.e p (m.factorization p)) +
        ∑ p ∈ d.factors.S₀, d.e p (n.factorization p) := by
    unfold initialExponent
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p hp => hlocal p)
  rw [d.exponent_eq_finsupp_direct, d.exponent_eq_finsupp_direct,
    d.exponent_eq_finsupp_direct]
  simp only [Nat.factorization_mul_of_coprime hcop, Finsupp.add_apply,
    Finsupp.sum_add_index_of_disjoint hdis]
  omega

/-- Exact multiplicativity after normalization by U(1), without division
or a claim that exceptional zero-valuation marks equal one. -/
theorem unitMark_mul_mul_one {m n : ℕ} (hcop : m.Coprime n) :
    d.unitMark (m * n) * d.unitMark 1 = d.unitMark m * d.unitMark n := by
  have hdis : Disjoint m.factorization.support n.factorization.support :=
    hcop.disjoint_primeFactors
  have hlocal (p : ℕ) :
      d.u p (m.factorization p + n.factorization p) * d.u p 0 =
        d.u p (m.factorization p) * d.u p (n.factorization p) := by
    by_cases hm : m.factorization p = 0
    · simp [hm, mul_comm]
    · have hn : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
        (fun hpn => Finset.disjoint_left.mp hdis (Finsupp.mem_support_iff.mpr hm) hpn)
      simp [hn]
  have hS : (∏ p ∈ d.factors.S₀,
      d.u p (m.factorization p + n.factorization p)) * (∏ p ∈ d.factors.S₀, d.u p 0) =
      (∏ p ∈ d.factors.S₀, d.u p (m.factorization p)) *
        ∏ p ∈ d.factors.S₀, d.u p (n.factorization p) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => hlocal p)
  rw [d.unitMark_eq_finsupp, d.unitMark_eq_finsupp, d.unitMark_eq_finsupp,
    d.unitMark_eq_finsupp]
  simp only [Nat.factorization_mul_of_coprime hcop, Finsupp.add_apply,
    Finsupp.prod_add_index_of_disjoint hdis, Nat.factorization_one,
    Finsupp.zero_apply, Finsupp.prod_zero_index, mul_one]
  calc
    _ = ((∏ p ∈ d.factors.S₀, d.u p (m.factorization p + n.factorization p)) *
        (∏ p ∈ d.factors.S₀, d.u p 0)) *
      (m.factorization.prod (fun p v => if p ∈ d.factors.S₀ then 1 else d.u p v) *
        n.factorization.prod (fun p v => if p ∈ d.factors.S₀ then 1 else d.u p v)) := by ring
    _ = _ := by rw [hS]; ring

/-- The ordinary prime contributes its first exponent on top of A0. -/
theorem exponent_prime (p : ℕ) (hp : Nat.Prime p) (hS : p ∉ d.factors.S₀) :
    d.exponent p = d.initialExponent + d.e p 1 := by
  rw [d.exponent_eq_finsupp_direct]
  have hex : (∑ q ∈ d.factors.S₀, d.e q (p.factorization q)) = d.initialExponent := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqp : q ≠ p := by intro h; subst q; exact hS hq
    simp [hp.factorization, hqp, Ne.symm hqp]
  rw [hex, hp.factorization]
  simp [hS, (d.ordinary_zero p hp hS).1]

/-- An ordinary simple prime does not change the full mark, including its
exceptional zero-valuation factor. -/
theorem unitMark_prime (p : ℕ) (hp : Nat.Prime p) (hS : p ∉ d.factors.S₀) :
    d.unitMark p = d.unitMark 1 := by
  rw [d.unitMark_eq_finsupp, d.unitMark_eq_finsupp]
  have hex : (∏ q ∈ d.factors.S₀, d.u q (p.factorization q)) =
      ∏ q ∈ d.factors.S₀, d.u q 0 := by
    apply Finset.prod_congr rfl
    intro q hq
    have hqp : q ≠ p := by intro h; subst q; exact hS hq
    simp [hp.factorization, hqp, Ne.symm hqp]
  have hu : d.u p 1 = 1 := by
    by_cases hP : p ∈ d.factors.P₀
    · exact (d.ordinary_one_active p hP).2
    · exact (d.ordinary_one_inactive p hp hS hP).2
  rw [hex, hp.factorization]
  simp [hS, hu, (d.ordinary_zero p hp hS).2]

@[simp] theorem unitMark_one_eq : d.unitMark 1 = ∏ p ∈ d.factors.S₀, d.u p 0 := by
  simp [PartiallyActiveData.unitMark]

theorem exceptional_unit_zero_ne (p : ℕ) (hp : p ∈ d.factors.S₀) : d.u p 0 ≠ 0 := by
  intro hz
  have hf := d.factor p (d.factors.S₀_prime p hp) 0
  have hlocal : d.factors.localFactor p 0 ≠ 0 := by
    simpa [PartiallyActiveFactors.localFactor, hp] using d.factors.H_zero p hp
  apply hlocal
  rw [hf, hz, mul_zero]

theorem unitMark_one_ne_zero : d.unitMark 1 ≠ 0 := by
  rw [d.unitMark_one_eq]
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => d.exceptional_unit_zero_ne p hp)

theorem unitMark_one_coprime : Nat.Coprime (d.unitMark 1).natAbs c := by
  rw [d.unitMark_one_eq]
  have habs (F : Finset ℕ) : (∏ p ∈ F, d.u p 0).natAbs = ∏ p ∈ F, (d.u p 0).natAbs := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert p F hp ih => simp only [Finset.prod_insert hp, Int.natAbs_mul, ih]
  rw [habs]
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply d.unit p (d.factors.S₀_prime p hp) 0
  simpa [PartiallyActiveFactors.localFactor, hp] using d.factors.H_zero p hp

/-- A squarefree quotient avoiding the exceptional primes has only the
ordinary first exponents t or zero. -/
theorem ordinaryExponent_squarefree (q : ℕ) (hq : Squarefree q)
    (hS : ∀ p ∈ d.factors.S₀, ¬p ∣ q) :
    q.factorization.sum (fun p v => if p ∈ d.factors.S₀ then 0 else d.e p v) =
      t * d.activeOmega q := by
  rw [Finsupp.sum, Nat.support_factorization]
  calc
    _ = ∑ p ∈ q.primeFactors, if p ∈ d.factors.P₀ then t * d.factors.primeMultiplier p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hpS : p ∉ d.factors.S₀ := fun h => hS p h hdvd
      rw [Nat.factorization_eq_one_of_squarefree hq hprime hdvd, if_neg hpS]
      by_cases hpP : p ∈ d.factors.P₀
      · simp only [if_pos hpP, (d.ordinary_one_active p hpP).1]
      · simp only [if_neg hpP, (d.ordinary_one_inactive p hprime hpS hpP).1]
    _ = t * d.activeOmega q := by
      rw [← Finset.sum_filter]
      simp [activeOmega, Finset.mul_sum]

theorem ordinaryUnit_squarefree (q : ℕ) (hq : Squarefree q)
    (hS : ∀ p ∈ d.factors.S₀, ¬p ∣ q) :
    q.factorization.prod (fun p v => if p ∈ d.factors.S₀ then 1 else d.u p v) = 1 := by
  rw [Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_eq_one
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hpS : p ∉ d.factors.S₀ := fun h => hS p h hdvd
  rw [Nat.factorization_eq_one_of_squarefree hq hprime hdvd, if_neg hpS]
  by_cases hpP : p ∈ d.factors.P₀
  · exact (d.ordinary_one_active p hpP).2
  · exact (d.ordinary_one_inactive p hprime hpS hpP).2

/-- Exact exponent decomposition. No multiplicativity of the exponent at
shared primes, no subtraction of E(1), and no all-active assumption. -/
theorem exponent_mul_squarefree {A q : ℕ} (hcop : A.Coprime q)
    (hq : Squarefree q) (hS : ∀ p ∈ d.factors.S₀, ¬p ∣ q) :
    d.exponent (A * q) = d.exponent A + t * d.activeOmega q := by
  rw [d.exponent_eq_finsupp_direct, d.exponent_eq_finsupp_direct]
  simp only [Nat.factorization_mul_of_coprime hcop]
  have hfirst : (∑ p ∈ d.factors.S₀,
      d.e p ((A.factorization + q.factorization) p)) =
      ∑ p ∈ d.factors.S₀, d.e p (A.factorization p) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (hS p hp), add_zero]
  rw [hfirst, Finsupp.sum_add_index_of_disjoint
    (show Disjoint A.factorization.support q.factorization.support from
      hcop.disjoint_primeFactors), d.ordinaryExponent_squarefree q hq hS]
  omega

/-- The entire unit mark, including every exceptional factor, is restored. -/
theorem unitMark_mul_squarefree {A q : ℕ} (hcop : A.Coprime q)
    (hq : Squarefree q) (hS : ∀ p ∈ d.factors.S₀, ¬p ∣ q) :
    d.unitMark (A * q) = d.unitMark A := by
  rw [d.unitMark_eq_finsupp, d.unitMark_eq_finsupp]
  simp only [Nat.factorization_mul_of_coprime hcop]
  have hfirst : (∏ p ∈ d.factors.S₀,
      d.u p ((A.factorization + q.factorization) p)) =
      ∏ p ∈ d.factors.S₀, d.u p (A.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (hS p hp), add_zero]
  rw [hfirst, Finsupp.prod_add_index_of_disjoint
    (show Disjoint A.factorization.support q.factorization.support from
      hcop.disjoint_primeFactors), d.ordinaryUnit_squarefree q hq hS, mul_one]

/-- All prime valuations, including the exceptional ones, are counted once. -/
private theorem valuation_sum_split (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, n.factorization p) +
      (∑ p ∈ n.factorization.support \ S, n.factorization p) =
      ArithmeticFunction.cardFactors n := by
  have hs : (∑ p ∈ S ∩ n.factorization.support, n.factorization p) =
      ∑ p ∈ S, n.factorization p := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro p hp hnot
    exact Finsupp.notMem_support_iff.mp
      (fun hpf => hnot (Finset.mem_inter.mpr ⟨hp, hpf⟩))
  rw [← hs, Finset.inter_comm]
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
  exact Finset.sum_inter_add_sum_sdiff _ _ _

/-- The full Ω-majorant needed by pair gaps, outer sources and both signs
of the shift, with the exceptional constant counted exactly once. -/
theorem exponent_le_initial_add_Omega (n : ℕ) :
    (d.exponent n : ℝ) ≤ d.initialExponent + d.C * ArithmeticFunction.cardFactors n := by
  have hS : (∑ p ∈ d.factors.S₀, (d.e p (n.factorization p) : ℝ)) ≤
      ∑ p ∈ d.factors.S₀, ((d.e p 0 : ℝ) + d.C * n.factorization p) :=
    Finset.sum_le_sum (fun p hp => d.exponent_exceptional p hp _)
  have hO : (∑ p ∈ n.factorization.support \ d.factors.S₀,
      (d.e p (n.factorization p) : ℝ)) ≤
      ∑ p ∈ n.factorization.support \ d.factors.S₀, d.C * n.factorization p := by
    apply Finset.sum_le_sum
    intro p hp
    have hp' := Finset.mem_sdiff.mp hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors
      (by simpa only [Nat.support_factorization] using hp'.1)
    exact d.exponent_ordinary p hprime hp'.2 _
  have hv := valuation_sum_split d.factors.S₀ n
  have hvR : (∑ p ∈ d.factors.S₀, (n.factorization p : ℝ)) +
      (∑ p ∈ n.factorization.support \ d.factors.S₀, (n.factorization p : ℝ)) =
        ArithmeticFunction.cardFactors n := by exact_mod_cast hv
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hS hO
  unfold PartiallyActiveData.exponent initialExponent
  push_cast
  have hcv := congrArg (fun x : ℝ => d.C * x) hvR
  nlinarith only [hS, hO, hcv]

#print axioms exponent_mul_add_initial
#print axioms unitMark_mul_mul_one
#print axioms exponent_mul_squarefree
#print axioms exponent_le_initial_add_Omega

end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
