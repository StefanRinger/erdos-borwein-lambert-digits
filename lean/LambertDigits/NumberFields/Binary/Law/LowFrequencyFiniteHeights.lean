import LambertDigits.NumberFields.Binary.Law.LowFrequencyLocalHeights
import LambertDigits.Binary.FiniteEncoding

/-!
# Finite valuations determine the actual height correction

Outside the finite set, squares of all primes are excluded. On the finite
set, the valuation cap is not exceeded. The periodic valuation vector
then determines the local correction and hence the exact comparison
between actual and active heights.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Binary.FiniteEncoding

variable {c t : ℕ} (d : PartiallyActiveData c t)

def localPrimeCorrection (p v : ℕ) : ℤ :=
  (d.e p v : ℤ) - if p ∈ d.factors.P₀ ∧ v ≠ 0 then (t : ℤ) * d.factors.primeMultiplier p else 0

theorem local_prime_correction_ordinary_le_one {p v : ℕ}
    (hp : Nat.Prime p) (hS : p ∉ d.factors.S₀) (hv : v ≤ 1) :
    d.localPrimeCorrection p v = 0 := by
  by_cases hv0 : v = 0
  · simp [localPrimeCorrection, hv0, (d.ordinary_zero p hp hS).1]
  have hv1 : v = 1 := by omega
  by_cases hP : p ∈ d.factors.P₀
  · simp [localPrimeCorrection, hv1, hP, (d.ordinary_one_active p hP).1]
  · simp [localPrimeCorrection, hv1, hP, (d.ordinary_one_inactive p hp hS hP).1]

theorem exponent_eq_sum_superset (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hS : d.factors.S₀ ⊆ S)
    (n : ℕ) (hN : n.primeFactors ⊆ S) :
    d.exponent n = ∑ p ∈ S, d.e p (n.factorization p) := by
  change (∑ p ∈ d.factors.S₀, d.e p (n.factorization p)) +
    (∑ p ∈ n.factorization.support \ d.factors.S₀, d.e p (n.factorization p)) = _
  rw [Nat.support_factorization]
  have hrest : (∑ p ∈ n.primeFactors \ d.factors.S₀, d.e p (n.factorization p)) =
      ∑ p ∈ S \ d.factors.S₀, d.e p (n.factorization p) := by
    apply sum_subset
    · intro p hp
      exact mem_sdiff.mpr ⟨hN (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
    · intro p hp hnot
      have hnp : p ∉ n.primeFactors := by
        intro hnp
        exact hnot (mem_sdiff.mpr ⟨hnp, (mem_sdiff.mp hp).2⟩)
      have hv : n.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hnp
      rw [hv]
      exact (d.ordinary_zero p (hprime p (mem_sdiff.mp hp).1) (mem_sdiff.mp hp).2).1
  rw [hrest]
  have hi : S ∩ d.factors.S₀ = d.factors.S₀ := inter_eq_right.mpr hS
  calc
    _ = (∑ p ∈ S ∩ d.factors.S₀, d.e p (n.factorization p)) +
        (∑ p ∈ S \ d.factors.S₀, d.e p (n.factorization p)) := by rw [hi]
    _ = _ := sum_inter_add_sum_sdiff _ _ _

theorem activeOmega_eq_sum_superset (S : Finset ℕ) (n : ℕ)
    (hN : n.primeFactors ⊆ S) :
    d.activeOmega n = ∑ p ∈ S,
      if p ∈ d.factors.P₀ ∧ n.factorization p ≠ 0 then d.factors.primeMultiplier p else 0 := by
  rw [← sum_filter]
  unfold activeOmega
  congr 1
  ext p
  have hpf : p ∈ n.primeFactors ↔ n.factorization p ≠ 0 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  simp only [mem_filter]
  exact ⟨fun h => ⟨hN h.1, h.2, hpf.mp h.1⟩,
    fun h => ⟨hpf.mpr h.2.2, h.2.1⟩⟩

theorem local_height_correction_eq_sum_superset (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hS : d.factors.S₀ ⊆ S)
    (n : ℕ) (hN : n.primeFactors ⊆ S) :
    d.localHeightCorrection n = ∑ p ∈ S, d.localPrimeCorrection p (n.factorization p) := by
  unfold localHeightCorrection localPrimeCorrection
  rw [d.exponent_eq_sum_superset S hprime hS n hN,
    d.activeOmega_eq_sum_superset S n hN]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  split_ifs <;> ring

/-- Exact finite control, before introducing any finite encoding. -/
theorem local_height_correction_eq_of_local_agreement (F : Finset ℕ)
    (hF : d.factors.S₀ ⊆ F) (n m : ℕ)
    (hn : ∀ p, Nat.Prime p → p ∉ F → n.factorization p ≤ 1)
    (hm : ∀ p, Nat.Prime p → p ∉ F → m.factorization p ≤ 1)
    (hlocal : ∀ p ∈ F,
      d.localPrimeCorrection p (n.factorization p) =
        d.localPrimeCorrection p (m.factorization p)) :
    d.localHeightCorrection n = d.localHeightCorrection m := by
  let S := d.factors.S₀ ∪ (n.primeFactors ∪ m.primeFactors)
  have hprime : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact d.factors.S₀_prime p hp
    · rcases mem_union.mp hp with hp | hp <;> exact Nat.prime_of_mem_primeFactors hp
  have hS : d.factors.S₀ ⊆ S := subset_union_left
  have hnS : n.primeFactors ⊆ S := subset_union_left.trans subset_union_right
  have hmS : m.primeFactors ⊆ S := subset_union_right.trans subset_union_right
  rw [d.local_height_correction_eq_sum_superset S hprime hS n hnS,
    d.local_height_correction_eq_sum_superset S hprime hS m hmS]
  apply sum_congr rfl
  intro p hp
  by_cases hpF : p ∈ F
  · exact hlocal p hpF
  · have hpS : p ∉ d.factors.S₀ := fun h => hpF (hF h)
    rw [d.local_prime_correction_ordinary_le_one (hprime p hp) hpS (hn p (hprime p hp) hpF),
      d.local_prime_correction_ordinary_le_one (hprime p hp) hpS (hm p (hprime p hp) hpF)]

/-- The original ordinary encoding merges valuations zero and one. Their
local correction is zero, so this merge loses no height information. -/
theorem local_prime_correction_eq_of_category {p k v w : ℕ}
    (hp : Nat.Prime p) (hv : v ≤ k) (hw : w ≤ k)
    (hcat : valuationCategory d.factors.S₀ k p v =
      valuationCategory d.factors.S₀ k p w) :
    d.localPrimeCorrection p v = d.localPrimeCorrection p w := by
  have he := congrArg Fin.val hcat
  by_cases hS : p ∈ d.factors.S₀
  · simp only [valuationCategory, if_pos hS] at he
    have hvw : v = w := by omega
    rw [hvw]
  · simp only [valuationCategory, if_neg hS] at he
    by_cases hv1 : v ≤ 1
    · have hw1 : w ≤ 1 := by omega
      rw [d.local_prime_correction_ordinary_le_one hp hS hv1,
        d.local_prime_correction_ordinary_le_one hp hS hw1]
    · have hvw : v = w := by omega
      rw [hvw]

/-- Equal finite source configurations determine the exact correction
after the prescribed square and valuation exclusions. -/
theorem local_height_correction_eq_of_finite_config (F : Finset ℕ) (k n m : ℕ)
    (hprime : ∀ p ∈ F, Nat.Prime p) (hF : d.factors.S₀ ⊆ F)
    (hn : ∀ p, Nat.Prime p → p ∉ F → n.factorization p ≤ 1)
    (hm : ∀ p, Nat.Prime p → p ∉ F → m.factorization p ≤ 1)
    (hncap : ∀ p ∈ F, n.factorization p ≤ k)
    (hmcap : ∀ p ∈ F, m.factorization p ≤ k)
    (hcfg : finiteValuationConfig F d.factors.S₀ k n =
      finiteValuationConfig F d.factors.S₀ k m) :
    d.localHeightCorrection n = d.localHeightCorrection m := by
  apply d.local_height_correction_eq_of_local_agreement F hF n m hn hm
  intro p hp
  exact d.local_prime_correction_eq_of_category (hprime p hp) (hncap p hp) (hmcap p hp)
    (congrFun hcfg ⟨p, hp⟩)

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.local_height_correction_eq_of_finite_config
