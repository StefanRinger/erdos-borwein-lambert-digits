import LambertDigits.MultiValue.Model.WeightedAtoms
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Tauto

/-! # Weighted atoms of the actual finite prime-subset model

The construction uses the largest class in a core prime window as a
pivot. The disjoint union is decomposed exactly at the level of subsets
and Bernoulli weights; independence is proved by that finite identity.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model

open Finset LambertDigits.Digits.Foundation.Resonant
open scoped BigOperators Classical

/-- a subset of a disjoint union is reconstructed from
its two intersections.
-/
theorem subset_union_split {α : Type*} [DecidableEq α]
    {P Q d : Finset α} (hd : d ⊆ P ∪ Q) :
    (d ∩ P) ∪ (d ∩ Q) = d := by
  rw [← inter_union_distrib_left, inter_eq_left.mpr hd]

/-- the exact decomposition of any finite subset sum
over two disjoint prime classes.
-/
theorem sum_powerset_disjoint_union {α : Type*} [DecidableEq α]
    (P Q : Finset α) (hPQ : Disjoint P Q) (f : Finset α → ℝ) :
    (∑ d ∈ (P ∪ Q).powerset, f d) =
      ∑ d ∈ P.powerset, ∑ e ∈ Q.powerset, f (d ∪ e) := by
  rw [← sum_product']
  apply sum_bij (fun d _ => (d ∩ P, d ∩ Q))
  · intro d _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · intro d hd e he hde
    have hP := congrArg Prod.fst hde
    have hQ := congrArg Prod.snd hde
    dsimp only at hP hQ
    calc
      d = (d ∩ P) ∪ (d ∩ Q) := (subset_union_split (mem_powerset.mp hd)).symm
      _ = (e ∩ P) ∪ (e ∩ Q) := by rw [hP, hQ]
      _ = e := subset_union_split (mem_powerset.mp he)
  · intro z hz
    obtain ⟨hd, he⟩ := mem_product.mp hz
    have hd' := mem_powerset.mp hd
    have he' := mem_powerset.mp he
    refine ⟨z.1 ∪ z.2, mem_powerset.mpr (union_subset_union hd' he'), ?_⟩
    apply Prod.ext
    · ext x
      constructor
      · intro hx
        obtain ⟨hunion, hxP⟩ := mem_inter.mp hx
        rcases mem_union.mp hunion with hx | hx
        · exact hx
        · exact (disjoint_left.mp hPQ hxP (he' hx)).elim
      · intro hx
        exact mem_inter.mpr ⟨mem_union.mpr (Or.inl hx), hd' hx⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨hunion, hxQ⟩ := mem_inter.mp hx
        rcases mem_union.mp hunion with hx | hx
        · exact (disjoint_left.mp hPQ (hd' hx) hxQ).elim
        · exact hx
      · intro hx
        exact mem_inter.mpr ⟨mem_union.mpr (Or.inr hx), he' hx⟩
  · intro d hd
    exact congrArg f (subset_union_split (mem_powerset.mp hd)).symm

/-- the literal Bernoulli weight on two disjoint
prime windows factors as the product of their literal weights.
-/
theorem bernoulliWeight_disjoint_union {P Q d e : Finset ℕ}
    (hPQ : Disjoint P Q) (hd : d ⊆ P) (he : e ⊆ Q) :
    bernoulliWeight (P ∪ Q) (d ∪ e) =
      bernoulliWeight P d * bernoulliWeight Q e := by
  have hde : Disjoint d e := hPQ.mono hd he
  have hrem : (P ∪ Q) \ (d ∪ e) = (P \ d) ∪ (Q \ e) := by
    ext x
    have hdP : x ∈ d → x ∈ P := fun hx => hd hx
    have heQ : x ∈ e → x ∈ Q := fun hx => he hx
    have hno : ¬(x ∈ P ∧ x ∈ Q) := fun h => disjoint_left.mp hPQ h.1 h.2
    simp only [mem_sdiff, mem_union]
    tauto
  have hremdis : Disjoint (P \ d) (Q \ e) := hPQ.mono sdiff_subset sdiff_subset
  unfold bernoulliWeight
  rw [prod_union hde, hrem, prod_union hremdis]
  ring

/-- the weighted exponent under a pivot class and
the remaining prime classes has an exact product-law expression.
-/
theorem weighted_prime_atom_split {P Q : Finset ℕ}
    (hPQ : Disjoint P Q) (weight : ℕ → ℕ) (pivotWeight : ℕ)
    (hweight : ∀ p ∈ P, weight p = pivotWeight) (target : ℕ) :
    (∑ d ∈ (P ∪ Q).powerset with (∑ p ∈ d, weight p) = target,
      bernoulliWeight (P ∪ Q) d) =
      ∑ e ∈ Q.powerset,
        ∑ d ∈ P.powerset with pivotWeight * d.card + (∑ p ∈ e, weight p) = target,
          bernoulliWeight P d * bernoulliWeight Q e := by
  rw [sum_filter]
  rw [sum_powerset_disjoint_union P Q hPQ]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [sum_filter]
  apply sum_congr rfl
  intro d hd
  have hd' := mem_powerset.mp hd
  have he' := mem_powerset.mp he
  have hcount : (∑ p ∈ d ∪ e, weight p) =
      pivotWeight * d.card + ∑ p ∈ e, weight p := by
    rw [sum_union (hPQ.mono hd' he')]
    have hconst : (∑ p ∈ d, weight p) = d.card * pivotWeight := by
      calc
        _ = ∑ _p ∈ d, pivotWeight := sum_congr rfl (fun p hp => hweight p (hd' hp))
        _ = _ := by simp
    rw [hconst, Nat.mul_comm d.card pivotWeight]
  rw [hcount, bernoulliWeight_disjoint_union hPQ hd' he']

/-- a positively weighted prime pivot controls every
atom of the genuine weighted Bernoulli law of the whole prime window.
No independent-law premise remains in this statement.
-/
theorem weighted_prime_atom_le_two_div_sqrt {P Q : Finset ℕ} {w z : ℕ}
    (hPQ : Disjoint P Q) (hw : 8 ≤ w) (hP : P ⊆ middleWindow w z)
    (hQ : ∀ p ∈ Q, 1 ≤ p) {A : ℝ} (hA : 4 ≤ A)
    (hmean : A / 2 ≤ ∑ p ∈ P, (p : ℝ)⁻¹)
    (weight : ℕ → ℕ) {pivotWeight : ℕ} (hweight_pos : 0 < pivotWeight)
    (hweight : ∀ p ∈ P, weight p = pivotWeight) (target : ℕ) :
    (∑ d ∈ (P ∪ Q).powerset with (∑ p ∈ d, weight p) = target,
      bernoulliWeight (P ∪ Q) d) ≤ 2 / Real.sqrt A := by
  rw [weighted_prime_atom_split hPQ weight pivotWeight hweight target]
  exact weighted_prime_window_atom_le hw hP hA hmean Q.powerset
    (bernoulliWeight Q) (fun e => ∑ p ∈ e, weight p)
    (fun _ _ => bernoulliWeight_nonneg hQ) (sum_bernoulliWeight Q)
    hweight_pos target

end LambertDigits.MultiValue.Model
