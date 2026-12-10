import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ResonantFinite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Powerset

/-!
# Exact square-free sieve patterns

The value `none` records every middle-prime square.  Consequently the events
`exactCore P m = some d` are disjoint but are not an exhaustive partition.
Their comparison mass is `V / d`, not the Bernoulli mass `V / φ(d)`.

All lemmas here are finite.  No sieve or local limit theorem is an axiom.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

def exactCore (P : Finset ℕ) (m : ℕ) : Option (Finset ℕ) :=
  if ∀ p ∈ P, ¬ p ^ 2 ∣ m then some (P.filter (fun p => p ∣ m)) else none

theorem exactCore_eq_some_iff (P d : Finset ℕ) (m : ℕ) :
    exactCore P m = some d ↔
      (∀ p ∈ P, ¬ p ^ 2 ∣ m) ∧ P.filter (fun p => p ∣ m) = d := by
  unfold exactCore
  split_ifs with h
  · constructor
    · intro he
      exact ⟨h, Option.some.inj he⟩
    · rintro ⟨_, he⟩
      exact congrArg some he
  · constructor
    · intro he
      cases he
    · rintro ⟨h', _⟩
      exact (h h').elim

theorem exactCore_some_subset {P d : Finset ℕ} {m : ℕ}
    (h : exactCore P m = some d) : d ⊆ P := by
  rw [← (exactCore_eq_some_iff P d m).mp h |>.2]
  exact filter_subset _ _

theorem exactCore_some_dvd {P d : Finset ℕ} {m p : ℕ}
    (h : exactCore P m = some d) (hp : p ∈ d) : p ∣ m := by
  rw [← (exactCore_eq_some_iff P d m).mp h |>.2] at hp
  exact (mem_filter.mp hp).2

theorem exactCore_some_not_square {P d : Finset ℕ} {m p : ℕ}
    (h : exactCore P m = some d) (hp : p ∈ P) : ¬p ^ 2 ∣ m :=
  ((exactCore_eq_some_iff P d m).mp h).1 p hp

theorem exactCore_none_iff (P : Finset ℕ) (m : ℕ) :
    exactCore P m = none ↔ ∃ p ∈ P, p ^ 2 ∣ m := by
  simp only [exactCore]
  split_ifs with h
  · constructor
    · intro he
      cases he
    · rintro ⟨p, hp, hsq⟩
      exact (h p hp hsq).elim
  · simpa using h

noncomputable def coreWeight (P d : Finset ℕ) : ℝ :=
  (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ d, (p : ℝ)⁻¹

theorem coreWeight_nonneg {P d : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p) :
    0 ≤ coreWeight P d := by
  apply mul_nonneg
  · apply prod_nonneg
    intro p hp
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp'
    linarith
  · exact prod_nonneg fun p hp => inv_nonneg.mpr (Nat.cast_nonneg p)

theorem coreWeight_eq_div (P d : Finset ℕ) :
    coreWeight P d = (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) / ∏ p ∈ d, (p : ℝ) := by
  simp only [coreWeight, prod_inv_distrib, div_eq_mul_inv]

theorem sum_coreWeight (P : Finset ℕ) :
    (∑ d ∈ P.powerset, coreWeight P d) = ∏ p ∈ P, (1 - (p : ℝ)⁻¹ ^ 2) := by
  unfold coreWeight
  rw [← mul_sum, ← prod_one_add, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  ring

theorem sum_coreWeight_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    (∑ d ∈ P.powerset, coreWeight P d) ≤ 1 := by
  rw [sum_coreWeight]
  apply prod_le_one₀
  · intro p hp
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have hi : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp'
    have hz : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    nlinarith
  · intro p hp
    nlinarith [sq_nonneg ((p : ℝ)⁻¹)]

theorem sum_subset_prod_containing {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℝ) {p : α} (hp : p ∈ P) :
    (∑ d ∈ P.powerset with p ∈ d, ∏ q ∈ d, f q) =
      f p * ∏ q ∈ P.erase p, (1 + f q) := by
  conv_lhs => rw [← insert_erase hp, sum_filter,
    sum_powerset_insert (show p ∉ P.erase p by simp)]
  have hnone : (∑ d ∈ (P.erase p).powerset, if p ∈ d then ∏ q ∈ d, f q else 0) = 0 := by
    apply sum_eq_zero
    intro d hd
    have hpd : p ∉ d := fun h => (notMem_erase p P) ((mem_powerset.mp hd) h)
    simp [hpd]
  rw [hnone, zero_add]
  simp only [mem_insert_self, ↓reduceIte]
  calc
    _ = ∑ d ∈ (P.erase p).powerset, f p * ∏ q ∈ d, f q := by
      apply sum_congr rfl
      intro d hd
      rw [prod_insert]
      exact fun h => (notMem_erase p P) ((mem_powerset.mp hd) h)
    _ = f p * ∏ q ∈ P.erase p, (1 + f q) := by rw [← mul_sum, ← prod_one_add]

theorem sum_coreWeight_containing {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) :
    (∑ d ∈ P.powerset with p ∈ d, coreWeight P d) =
      ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) *
        ∏ q ∈ P.erase p, (1 - (q : ℝ)⁻¹ ^ 2) := by
  unfold coreWeight
  rw [← mul_sum, sum_subset_prod_containing P (fun q => (q : ℝ)⁻¹) hp]
  rw [← prod_erase_mul P (fun q => 1 - (q : ℝ)⁻¹) hp]
  calc
    _ = ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) *
        ((∏ q ∈ P.erase p, (1 - (q : ℝ)⁻¹)) *
          ∏ q ∈ P.erase p, (1 + (q : ℝ)⁻¹)) := by ring
    _ = _ := by
      rw [← prod_mul_distrib]
      congr 1
      apply prod_congr rfl
      intro q hq
      ring

theorem sum_coreWeight_containing_le {P : Finset ℕ} {p : ℕ}
    (hP : ∀ q ∈ P, 1 ≤ q) (hp : p ∈ P) :
    (∑ d ∈ P.powerset with p ∈ d, coreWeight P d) ≤ (p : ℝ)⁻¹ := by
  rw [sum_coreWeight_containing hp]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hP p hp
  have hi : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp'
  have hz : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hprod : (∏ q ∈ P.erase p, (1 - (q : ℝ)⁻¹ ^ 2)) ≤ 1 := by
    rw [← sum_coreWeight]
    exact sum_coreWeight_le_one _ fun q hq => hP q (mem_of_mem_erase hq)
  have hmul := mul_le_mul_of_nonneg_left hprod (show
    0 ≤ (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) by positivity)
  nlinarith [sq_nonneg ((p : ℝ)⁻¹)]

end LambertDigits.Digits.Foundation.Resonant
