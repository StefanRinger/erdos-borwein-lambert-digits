import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SecondMoment
import Mathlib.Algebra.BigOperators.Field

/-!
# Marking tuples with too many large-prime coordinates

The good tuple count is an explicit finite set.  Its loss is bounded by the
sum of the actual coordinate counts, with the tuple size cancelled only after
the index Markov inequality has been proved.  This avoids a false union bound
which would lose an unnecessary factor M.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

def badCoordinateCount {ι : Type*} (u : Finset ι) (F : ι → ℕ) (R : ℕ) : ℕ :=
  (u.filter (fun i => R ≤ F i)).card

theorem badCoordinateCount_mul_le {ι : Type*} (u : Finset ι) (F : ι → ℕ) (R : ℕ) :
    badCoordinateCount u F R * R ≤ ∑ i ∈ u, F i := by
  unfold badCoordinateCount
  calc
    _ = ∑ _i ∈ u.filter (fun i => R ≤ F i), R := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ u.filter (fun i => R ≤ F i), F i :=
      sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ u, F i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)

theorem tuple_bad_indicator_le {ι : Type*} (u : Finset ι) (F : ι → ℕ)
    (R : ℕ) (q : ℝ) (hu : 0 < u.card) (hR : 0 < R) (hq : 0 < q) :
    (if q * u.card < (badCoordinateCount u F R : ℝ) then (1 : ℝ) else 0) ≤
      (∑ i ∈ u, (F i : ℝ)) / (q * u.card * R) := by
  have hden : (0 : ℝ) < q * u.card * R := by positivity
  have hsum : 0 ≤ ∑ i ∈ u, (F i : ℝ) := sum_nonneg fun i hi => by positivity
  split_ifs with hbad
  · apply (le_div_iff₀ hden).mpr
    have hcount : (badCoordinateCount u F R : ℝ) * R ≤ ∑ i ∈ u, (F i : ℝ) := by
      exact_mod_cast badCoordinateCount_mul_le u F R
    have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
    nlinarith
  · exact div_nonneg hsum hden.le

namespace ArithmeticSieveData

def allHits (D : ArithmeticSieveData) (n : ℕ) (u : Finset ℕ) : Prop :=
  ∀ i ∈ u, coreHit (D.family i) (D.core n i)

noncomputable def goodTupleNumber (D : ArithmeticSieveData) (M : ℕ)
    (F : ℕ → ℕ → ℕ) (R : ℕ) (q : ℝ) (n : ℕ) : ℕ :=
  ((D.shifts.powersetCard M).filter (fun u => D.allHits n u ∧
    (badCoordinateCount u (F n) R : ℝ) ≤ q * M)).card

theorem choose_hitNumber_eq_sum (D : ArithmeticSieveData) (M n : ℕ) :
    ((D.hitNumber n).choose M : ℝ) =
      ∑ u ∈ D.shifts.powersetCard M, if D.allHits n u then (1 : ℝ) else 0 := by
  calc
    _ = ∑ u ∈ D.shifts.powersetCard M,
        if ∀ i ∈ u, coreHit (D.family i) (D.core n i) then (1 : ℝ) else 0 :=
      choose_hit_count D.shifts (fun i => coreHit (D.family i) (D.core n i)) M
    _ = _ := by
      apply sum_congr rfl
      intro u hu
      by_cases h : D.allHits n u
      · have hh : ∀ i ∈ u, coreHit (D.family i) (D.core n i) := h
        rw [if_pos hh, if_pos h]
      · have hh : ¬∀ i ∈ u, coreHit (D.family i) (D.core n i) := h
        rw [if_neg hh, if_neg h]

theorem goodTupleNumber_le (D : ArithmeticSieveData) (M : ℕ)
    (F : ℕ → ℕ → ℕ) (R : ℕ) (q : ℝ) (n : ℕ) :
    D.goodTupleNumber M F R q n ≤ (D.hitNumber n).choose M := by
  unfold goodTupleNumber hitNumber hitCount
  rw [← card_powersetCard, powersetCard_filter_eq]
  apply card_le_card
  intro u hu
  rcases mem_filter.mp hu with ⟨hu, hall, hgood⟩
  exact mem_filter.mpr ⟨hu, hall⟩

theorem goodTupleNumber_loss_eq (D : ArithmeticSieveData) (M : ℕ)
    (F : ℕ → ℕ → ℕ) (R : ℕ) (q : ℝ) (n : ℕ) :
    ((D.hitNumber n).choose M : ℝ) - D.goodTupleNumber M F R q n =
      ∑ u ∈ D.shifts.powersetCard M,
        (if D.allHits n u then (1 : ℝ) else 0) *
          (if q * M < (badCoordinateCount u (F n) R : ℝ) then 1 else 0) := by
  rw [D.choose_hitNumber_eq_sum]
  simp only [goodTupleNumber, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u hu
  by_cases hh : D.allHits n u <;> by_cases hg :
      (badCoordinateCount u (F n) R : ℝ) ≤ q * M <;> simp [hh, hg]

theorem goodTupleNumber_loss_le (D : ArithmeticSieveData) (M : ℕ)
    (F : ℕ → ℕ → ℕ) (R : ℕ) (q : ℝ)
    (hM : 0 < M) (hR : 0 < R) (hq : 0 < q) (n : ℕ) :
    ((D.hitNumber n).choose M : ℝ) - D.goodTupleNumber M F R q n ≤
      (∑ u ∈ D.shifts.powersetCard M,
        (if D.allHits n u then (1 : ℝ) else 0) * ∑ i ∈ u, (F n i : ℝ)) /
          (q * M * R) := by
  rw [D.goodTupleNumber_loss_eq, sum_div]
  apply sum_le_sum
  intro u hu
  have hcard := (mem_powersetCard.mp hu).2
  have hmark := tuple_bad_indicator_le u (F n) R q (by omega) hR hq
  rw [hcard] at hmark
  by_cases hh : D.allHits n u
  · simpa only [if_pos hh, one_mul] using hmark
  · simp [hh]

noncomputable def markedHitTotal (D : ArithmeticSieveData) (M : ℕ)
    (F : ℕ → ℕ → ℕ) : ℝ :=
  ∑ u ∈ D.shifts.powersetCard M, ∑ i ∈ u,
    ∑ n ∈ D.sample, D.weight n * (if D.allHits n u then 1 else 0) * (F n i : ℝ)

theorem expected_goodTuple_loss_le (D : ArithmeticSieveData) (M : ℕ)
    (F : ℕ → ℕ → ℕ) (R : ℕ) (q : ℝ)
    (hM : 0 < M) (hR : 0 < R) (hq : 0 < q) :
    (∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose M : ℝ)) -
        (∑ n ∈ D.sample, D.weight n * (D.goodTupleNumber M F R q n : ℝ)) ≤
      D.markedHitTotal M F / (q * M * R) := by
  rw [← sum_sub_distrib]
  have hpoint := sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
    (D.goodTupleNumber_loss_le M F R q hM hR hq n) (D.weight_nonneg n hn))
  have hlhs : (∑ n ∈ D.sample, D.weight n *
      (((D.hitNumber n).choose M : ℝ) - D.goodTupleNumber M F R q n)) =
      ∑ n ∈ D.sample, (D.weight n * ((D.hitNumber n).choose M : ℝ) -
        D.weight n * (D.goodTupleNumber M F R q n : ℝ)) := by
    simp only [mul_sub]
  rw [hlhs] at hpoint
  have hrhs : (∑ n ∈ D.sample, D.weight n *
      ((∑ u ∈ D.shifts.powersetCard M,
        (if D.allHits n u then (1 : ℝ) else 0) * ∑ i ∈ u, (F n i : ℝ)) /
          (q * M * R))) = D.markedHitTotal M F / (q * M * R) := by
    simp only [← mul_div_assoc, ← sum_div]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    unfold markedHitTotal
    apply sum_congr rfl
    intro u hu
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro n hn
    ring
  rwa [hrhs] at hpoint

end ArithmeticSieveData

end LambertDigits.Digits.Foundation.Resonant
