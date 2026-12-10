import LambertDigits.Binary.Foundations
import LambertDigits.Digits.Laws.Arithmetic

/-!
# The exact rational proxy weight

All exceptional valuation-zero factors are retained. The identity is valid
with zeros and signs; no division by a local coefficient is performed.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary

theorem sourceType_apply {a : ℕ} (d : GeneralLocalData a) (q n p : ℕ) :
    (sourceType d q n).1 p =
      if p ∈ d.S₀ ∨ 2 ≤ n.factorization p then n.factorization p else 0 := by
  simp only [sourceType, Finsupp.filter_apply]

theorem sourceType_apply_exceptional {a : ℕ} (d : GeneralLocalData a)
    (q n : ℕ) {p : ℕ} (hp : p ∈ d.S₀) :
    (sourceType d q n).1 p = n.factorization p := by
  rw [sourceType_apply, if_pos (Or.inl hp)]

theorem sourceType_apply_repeated {a : ℕ} (d : GeneralLocalData a)
    (q n : ℕ) {p : ℕ} (hp : 2 ≤ n.factorization p) :
    (sourceType d q n).1 p = n.factorization p := by
  rw [sourceType_apply, if_pos (Or.inr hp)]

theorem sourceType_ordinary_support {a : ℕ} (d : GeneralLocalData a) (q n : ℕ) :
    (sourceType d q n).1.support \ d.S₀ =
      (n.factorization.support \ d.S₀).filter (fun p => 2 ≤ n.factorization p) := by
  ext p
  simp only [sourceType, Finsupp.support_filter, mem_sdiff, mem_filter]
  tauto

/-- Ordinary factors at exponent one cancel exactly against the common
base value. No sign assumption is used. -/
theorem typeWeight_source_product {a : ℕ} (d : GeneralLocalData a) (q n : ℕ) :
    typeWeight d (sourceType d q n) =
      (∏ p ∈ d.S₀, (d.H p (n.factorization p) : ℚ) /
        (a : ℚ) ^ (if n.factorization p = 0 then 0 else 1)) *
      ∏ p ∈ n.factorization.support \ d.S₀, (d.G p (n.factorization p) : ℚ) / a := by
  unfold typeWeight
  congr 1
  · apply prod_congr rfl
    intro p hp
    rw [sourceType_apply_exceptional d q n hp]
  · rw [sourceType_ordinary_support, prod_filter]
    apply prod_congr rfl
    intro p hp
    by_cases hrep : 2 ≤ n.factorization p
    · rw [if_pos hrep, sourceType_apply_repeated d q n hrep, if_pos hrep]
    · have hsupport := (mem_sdiff.mp hp).1
      have hnonzero := Finsupp.mem_support_iff.mp hsupport
      have hv : n.factorization p = 1 := by omega
      have hprime : Nat.Prime p := by
        by_contra hn
        exact hnonzero (Nat.factorization_eq_zero_of_not_prime n hn)
      rw [if_neg hrep, hv, d.G_one p hprime (mem_sdiff.mp hp).2]
      push_cast
      exact (div_self (by exact_mod_cast (by have := d.two_le_a; omega : a ≠ 0))).symm

theorem exceptional_denominator_count {a : ℕ} (d : GeneralLocalData a) (n : ℕ) :
    (∑ p ∈ d.S₀, if n.factorization p = 0 then 0 else 1) =
      (n.factorization.support ∩ d.S₀).card := by
  have hset : d.S₀.filter (fun p => n.factorization p ≠ 0) =
      n.factorization.support ∩ d.S₀ := by
    ext p
    simp only [mem_filter, mem_inter, Finsupp.mem_support_iff]
    tauto
  rw [← hset, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro p hp
  split_ifs <;> simp_all

/-- Equation's normalized local product, as an identity of rationals.
-/
theorem typeWeight_source_eq_coeff_div {a : ℕ} (d : GeneralLocalData a) (q n : ℕ) :
    typeWeight d (sourceType d q n) =
      (d.coeff n : ℚ) / (a : ℚ) ^ n.factorization.support.card := by
  rw [typeWeight_source_product, prod_div_distrib, prod_div_distrib,
    prod_pow_eq_pow_sum, exceptional_denominator_count, prod_const,
    div_mul_div_comm, ← pow_add, card_inter_add_card_sdiff]
  congr 1
  simp only [GeneralLocalData.coeff, Int.cast_mul, Int.cast_prod]

/-- A rational numerator for the actual proxy weight, without inverting
any of the potentially vanishing local factors. -/
theorem typeWeight_source_mul_pow {a : ℕ} (d : GeneralLocalData a) (q n : ℕ) :
    typeWeight d (sourceType d q n) * (a : ℚ) ^ n.factorization.support.card =
      (d.coeff n : ℚ) := by
  rw [typeWeight_source_eq_coeff_div]
  exact div_mul_cancel₀ _ (pow_ne_zero _
    (by exact_mod_cast (by have := d.two_le_a; omega : a ≠ 0)))

theorem omega_eq_support_card (n : ℕ) :
    LambertDigits.Digits.Laws.omega n = n.factorization.support.card := by
  rw [LambertDigits.Digits.Laws.omega, ArithmeticFunction.cardDistinctFactors_apply,
    Nat.support_factorization, ← Nat.toFinset_factors, List.card_toFinset]

/-- Integer-valued proxy height: small sources are not truncated at zero. -/
def proxyHeight (r t n : ℕ) : ℤ :=
  (n : ℤ) - ((t * LambertDigits.Digits.Laws.omega n / r : ℕ) : ℤ)

def proxySubcell (r t n : ℕ) : ℕ := t * LambertDigits.Digits.Laws.omega n % r

theorem proxySubcell_lt {r : ℕ} (hr : 0 < r) (t n : ℕ) :
    proxySubcell r t n < r := Nat.mod_lt _ hr

/-- Exact coefficient factorization at the retained type. -/
theorem coeff_eq_proxy_power {c t : ℕ} (d : GeneralLocalData (c ^ t)) (q n : ℕ) :
    (d.coeff n : ℝ) = (typeWeight d (sourceType d q n) : ℝ) *
      (c : ℝ) ^ (t * LambertDigits.Digits.Laws.omega n) := by
  have h := congrArg (fun z : ℚ => (z : ℝ)) (typeWeight_source_mul_pow d q n)
  push_cast at h
  rw [← pow_mul, ← omega_eq_support_card] at h
  exact h.symm

/-- The manuscript's exact proxy identity, including zeros and signs. -/
theorem proxy_identity {c r t : ℕ} (hc : 2 ≤ c)
    (d : GeneralLocalData (c ^ t)) (n : ℕ) :
    (d.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n =
      (c : ℝ) ^ proxySubcell r t n *
        (typeWeight d (sourceType d (phasePeriod r t) n) : ℝ) *
        ((c ^ r : ℕ) : ℝ) ^ (-proxyHeight r t n) := by
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hB0 : ((c ^ r : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hc0
  have hexp : (c : ℝ) ^ (t * LambertDigits.Digits.Laws.omega n) =
      (c : ℝ) ^ proxySubcell r t n *
        ((c ^ r : ℕ) : ℝ) ^ (t * LambertDigits.Digits.Laws.omega n / r) := by
    rw [proxySubcell, Nat.cast_pow, ← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [coeff_eq_proxy_power d (phasePeriod r t), hexp]
  unfold proxyHeight
  rw [neg_sub, zpow_sub₀ hB0, zpow_natCast, zpow_natCast]
  ring

#print axioms typeWeight_source_eq_coeff_div
#print axioms typeWeight_source_mul_pow
#print axioms proxy_identity

end LambertDigits.Binary
