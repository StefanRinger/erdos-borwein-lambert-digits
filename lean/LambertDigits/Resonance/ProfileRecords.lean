import LambertDigits.Resonance.ProfileCounts
import LambertDigits.MultiValue.Model.Exponential.Factorization

/-! # Reading exponent multisets from the labelled remainder -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential

variable {rank D : ℕ} {a : Fin rank → ℕ}

/-- No repeated large prime, and no small prime in the quotient by the dilation. -/
def Clean (W : PaperRestRecord rank D) (r : ℕ) : Prop :=
  W.repeatedLarge = 0 ∧ ∀ p ∈ D.primesLE, W.smallValuation p ≤ r.factorization p

/-- Arithmetic input of the row functions, including the dilation. -/
def siteCounts (P : Fin rank → Finset ℕ) (n : ℕ) : Fin rank → ℕ :=
  fun b => ((P b).filter (fun p => p ∣ n)).card

/-- Additive statistics of the positive valuations in a class. -/
def valueSum (Q : Set ℕ) (F : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors.filter (fun p => p ∈ Q), F (n.factorization p)

def correction (b : Fin rank) (F : ℕ → ℤ) (x : ℕ × Option (Fin rank) × ℕ) : ℤ :=
  if x.2.1 = some b then F x.1 - F 1 else 0

def recordSum (d : MultiValueData a) (b : Fin rank) (F : ℕ → ℤ)
    (W : PaperRestRecord rank D) (r : ℕ) (z : Fin rank → ℕ) : ℤ :=
  (∑ p ∈ D.primesLE.filter (fun p => p ∈ d.P b),
    F (W.smallValuation p - r.factorization p)) +
    ((z b + W.outsideClassCount b : ℕ) : ℤ) * F 1 + (W.repeatedLarge.map (correction b F)).sum

theorem Clean.recordSum_eq {W : PaperRestRecord rank D} {r : ℕ} (h : Clean W r)
    (d : MultiValueData a) (b : Fin rank) (F : ℕ → ℤ) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (z : Fin rank → ℕ) :
    recordSum d b F W r z = ((z b + W.outsideClassCount b : ℕ) : ℤ) := by
  unfold recordSum
  rw [sum_eq_zero, h1, h.1]
  · simp
  · intro p hp
    rw [Nat.sub_eq_zero_of_le (h.2 p (mem_filter.mp hp).1), h0]

theorem valueSum_split (d : MultiValueData a) (b : Fin rank) (F : ℕ → ℤ)
    (h0 : F 0 = 0) (D n : ℕ) :
    valueSum (d.P b) F n =
      (∑ p ∈ D.primesLE.filter (fun p => p ∈ d.P b), F (n.factorization p)) +
      ∑ p ∈ paperLargeClassPrimes d D n b, F (n.factorization p) := by
  let S := n.primeFactors.filter (fun p => p ∈ d.P b)
  have hsmall : (∑ p ∈ S.filter (fun p => p ≤ D), F (n.factorization p)) =
      ∑ p ∈ D.primesLE.filter (fun p => p ∈ d.P b), F (n.factorization p) := by
    apply sum_subset
    · intro p hp
      obtain ⟨hpS, hpD⟩ := mem_filter.mp hp
      have hpP := (mem_filter.mp hpS).2
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpD, d.P_prime b p hpP⟩, hpP⟩
    · intro p hp hnot
      obtain ⟨hpD, hpP⟩ := mem_filter.mp hp
      have hnp : p ∉ n.factorization.support := by
        rw [Nat.support_factorization]
        intro hp'
        exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨hp', hpP⟩, (Nat.mem_primesLE.mp hpD).1⟩)
      rw [Finsupp.notMem_support_iff.mp hnp, h0]
  have hlarge : S.filter (fun p => ¬p ≤ D) = paperLargeClassPrimes d D n b := by
    ext p
    simp only [S, paperLargeClassPrimes, paperLargePrimes, mem_filter,
      Nat.support_factorization, not_le]
    exact and_right_comm
  have hs := sum_filter_add_sum_filter_not S (fun p => p ≤ D) (fun p => F (n.factorization p))
  rw [hsmall, hlarge] at hs
  exact hs.symm

theorem repeatedCorrection (d : MultiValueData a) (b : Fin rank) (F : ℕ → ℤ)
    (D : ℕ) (P : Fin rank → Finset ℕ) (n : ℕ) :
    ((paperRestRecord d D P n).repeatedLarge.map (correction b F)).sum =
      ∑ p ∈ paperLargeClassPrimes d D n b, (F (n.factorization p) - F 1) := by
  simp only [paperRestRecord, Multiset.map_map, Function.comp_def, sum_map_val]
  unfold paperRepeatedPrimes paperLargeClassPrimes
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro p hp
  have hv : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (mem_filter.mp hp).1)
  by_cases hpb : p ∈ d.P b
  · by_cases h2 : 2 ≤ n.factorization p
    · simp [hpb, h2, correction, paperClassLabel_of_mem d hpb]
    · simp [show n.factorization p = 1 by omega]
  · have hlabel : paperClassLabel d p ≠ some b := by
      by_cases hactive : p ∈ d.P₀
      · obtain ⟨i, hi⟩ := hactive
        rw [paperClassLabel_of_mem d hi]
        exact fun he => hpb ((Option.some.inj he) ▸ hi)
      · simp [paperClassLabel_of_not_mem d hactive]
    simp [hpb, correction, hlabel]

theorem largeSum (d : MultiValueData a) (b : Fin rank) (F : ℕ → ℤ)
    (D : ℕ) (P : Fin rank → Finset ℕ) {n : ℕ} (hn : 0 < n)
    (hP : ∀ p ∈ P b, p ∈ d.P b) (hPD : ∀ p ∈ P b, D < p) :
    (∑ p ∈ paperLargeClassPrimes d D n b, F (n.factorization p)) =
      ((siteCounts P n b + (paperRestRecord d D P n).outsideClassCount b : ℕ) : ℤ) * F 1 +
      ((paperRestRecord d D P n).repeatedLarge.map (correction b F)).sum := by
  rw [repeatedCorrection, sum_sub_distrib, sum_const, nsmul_eq_mul,
    paperLargeClass_count_split d D P b n hn hP hPD]
  simp only [siteCounts, paperRestRecord]
  ring

theorem valueSum_distinct (Q : Set ℕ) (n : ℕ) :
    valueSum Q (fun k => if k = 0 then 0 else 1) n = (distinctCount Q n : ℤ) := by
  unfold valueSum distinctCount
  calc
    _ = ∑ _p ∈ n.primeFactors.filter (fun p => p ∈ Q), (1 : ℤ) := by
      apply sum_congr rfl
      intro p hp
      have hp' := (mem_filter.mp hp).1
      rw [← Nat.support_factorization] at hp'
      simp [Finsupp.mem_support_iff.mp hp']
    _ = _ := by simp

theorem valueSum_total (Q : Set ℕ) (n : ℕ) :
    valueSum Q (fun k => (k : ℤ)) n = (totalCount Q n : ℤ) := by
  simp only [valueSum, totalCount, Nat.cast_sum]

theorem exponents_eq_of_valueSum {Q : Set ℕ} {m n : ℕ}
    (h : ∀ F : ℕ → ℤ, F 0 = 0 → valueSum Q F m = valueSum Q F n) :
    exponents Q m = exponents Q n := by
  apply Multiset.ext.mpr
  intro k
  have hcount (t : ℕ) :
      ((exponents Q t).count k : ℤ) =
        valueSum Q (fun v => if k = v then 1 else 0) t := by
    rw [exponents, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
    simp [valueSum, sum_boole]
  apply Nat.cast_injective (R := ℤ)
  rw [hcount, hcount]
  by_cases hk : k = 0
  · subst k
    have hz (t : ℕ) : valueSum Q (fun v => if 0 = v then 1 else 0) t = 0 := by
      apply sum_eq_zero
      intro p hp
      have hp' := (mem_filter.mp hp).1
      rw [← Nat.support_factorization] at hp'
      simp [Ne.symm (Finsupp.mem_support_iff.mp hp')]
    rw [hz, hz]
  · exact h _ (by simp [hk])

end LambertDigits.Resonance.Lattice
