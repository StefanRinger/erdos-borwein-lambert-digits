import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-! # Algebraic remainder bound for the bandwise CRT comparison

The algebraic step of Lemma of the paper bounds the remainder
of a product by an elementary symmetric sum of norms. This file replaces the
Taylor argument by induction on the finite set of factors, simultaneously for
all truncation orders. It does not assert the probabilistic CRT comparison.
-/

open Finset

namespace LambertDigits.Averages

variable {ι R : Type*}

section Symmetric

variable [CommSemiring R]

/-- The elementary symmetric sum `e_m(z)` used in Lemma, indexed by a finite set.
-/
noncomputable def elementarySymmetric (s : Finset ι) (z : ι → R) (m : ℕ) : R :=
  ∑ t ∈ s.powersetCard m, ∏ i ∈ t, z i

/-- The degree-zero symmetric sum in Lemma is the empty product.
-/
@[simp] theorem elementarySymmetric_zero (s : Finset ι) (z : ι → R) :
    elementarySymmetric s z 0 = 1 := by
  simp [elementarySymmetric]

/-- Positive-degree symmetric sums of the empty family vanish in Lemma.
-/
@[simp] theorem elementarySymmetric_empty_succ (z : ι → R) (m : ℕ) :
    elementarySymmetric ∅ z (m + 1) = 0 := by
  have h : (∅ : Finset ι).powersetCard (m + 1) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  simp [elementarySymmetric, h]

/-- Splitting subsets according to a new factor gives the symmetric-sum recurrence
used in the algebraic proof of Lemma.
-/
theorem elementarySymmetric_insert_succ [DecidableEq ι] (s : Finset ι) (z : ι → R)
    {a : ι} (ha : a ∉ s) (m : ℕ) :
    elementarySymmetric (insert a s) z (m + 1) =
      elementarySymmetric s z (m + 1) + z a * elementarySymmetric s z m := by
  have hnot {t : Finset ι} {k : ℕ} (ht : t ∈ s.powersetCard k) : a ∉ t :=
    fun hat => ha ((Finset.mem_powersetCard.mp ht).1 hat)
  have hd : Disjoint (s.powersetCard (m + 1)) ((s.powersetCard m).image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hti
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hti
    exact hnot ht (Finset.mem_insert_self a u)
  have hi : Set.InjOn (fun t : Finset ι => insert a t)
      (s.powersetCard m : Set (Finset ι)) := by
    intro t ht u hu htu
    simpa only [Finset.erase_insert (hnot ht), Finset.erase_insert (hnot hu)] using
      congrArg (fun v : Finset ι => v.erase a) htu
  rw [elementarySymmetric, Finset.powersetCard_succ_insert ha,
    Finset.sum_union hd, Finset.sum_image hi]
  change elementarySymmetric s z (m + 1) + _ = _
  congr 1
  rw [elementarySymmetric, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  exact Finset.prod_insert (hnot ht)

/-- The truncation of the product expansion obeys the same insertion recurrence;
this is the finite-sum identity needed for Lemma.
-/
theorem sum_elementarySymmetric_insert_succ [DecidableEq ι] (s : Finset ι)
    (z : ι → R) {a : ι} (ha : a ∉ s) (m : ℕ) :
    (∑ r ∈ range (m + 1), elementarySymmetric (insert a s) z r) =
      (∑ r ∈ range (m + 1), elementarySymmetric s z r) +
        z a * ∑ r ∈ range m, elementarySymmetric s z r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (elementarySymmetric (insert a s) z) (m + 1), ih,
      elementarySymmetric_insert_succ s z ha]
    simp only [Finset.sum_range_succ]
    ring

end Symmetric

section Remainder

variable [CommRing R]

/-- The product minus its expansion in degrees below `m`, as in Lemma.
-/
noncomputable def productRemainder (s : Finset ι) (z : ι → R) (m : ℕ) : R :=
  (∏ i ∈ s, (1 + z i)) - ∑ r ∈ range m, elementarySymmetric s z r

/-- The algebraic recurrence for the product remainder in Lemma. Its order-zero
term is the whole product, allowing simultaneous induction over all orders.
-/
theorem productRemainder_insert_succ [DecidableEq ι] (s : Finset ι) (z : ι → R)
    {a : ι} (ha : a ∉ s) (m : ℕ) :
    productRemainder (insert a s) z (m + 1) =
      productRemainder s z (m + 1) + z a * productRemainder s z m := by
  rw [productRemainder, Finset.prod_insert ha,
    sum_elementarySymmetric_insert_succ s z ha]
  unfold productRemainder
  ring

end Remainder

section Norm

variable [NormedCommRing R] [NormOneClass R]

/-- The algebraic remainder estimate underlying Lemma: if every factor `1 + z i`
has norm at most one, the order-`m` remainder is bounded by `e_m(‖z‖)`.
The proof is simultaneous in all truncation orders, including order zero.
-/
theorem norm_productRemainder_le (s : Finset ι) (z : ι → R) (m : ℕ)
    (hz : ∀ i ∈ s, ‖1 + z i‖ ≤ 1) :
    ‖productRemainder s z m‖ ≤ elementarySymmetric s (fun i => ‖z i‖) m := by
  classical
  revert m hz
  refine Finset.induction_on s ?_ ?_
  · intro m hz
    cases m with
    | zero => simp [productRemainder]
    | succ m => simp [productRemainder, Finset.sum_range_succ']
  · intro a s ha ih m hz
    have hs : ∀ i ∈ s, ‖1 + z i‖ ≤ 1 := fun i hi => hz i (Finset.mem_insert_of_mem hi)
    cases m with
    | zero =>
      simpa only [productRemainder, sum_range_zero, sub_zero, elementarySymmetric_zero]
        using (Finset.norm_prod_le (insert a s) (fun i => 1 + z i)).trans
          (Finset.prod_le_one₀ (fun i _ => norm_nonneg (1 + z i)) hz)
    | succ m =>
      rw [productRemainder_insert_succ s z ha, elementarySymmetric_insert_succ s _ ha]
      calc
        ‖productRemainder s z (m + 1) + z a * productRemainder s z m‖
            ≤ ‖productRemainder s z (m + 1)‖ + ‖z a * productRemainder s z m‖ :=
          norm_add_le _ _
        _ ≤ elementarySymmetric s (fun i => ‖z i‖) (m + 1) +
            ‖z a‖ * elementarySymmetric s (fun i => ‖z i‖) m :=
          add_le_add (ih (m + 1) hs) ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (ih m hs) (norm_nonneg _)))

/-- Lemma's algebraic product estimate, stated directly in terms of products
and elementary symmetric sums. This includes the complex-valued case of the paper.
-/
theorem norm_prod_sub_sum_elementarySymmetric_le (s : Finset ι) (z : ι → R) (m : ℕ)
    (hz : ∀ i ∈ s, ‖1 + z i‖ ≤ 1) :
    ‖(∏ i ∈ s, (1 + z i)) - ∑ r ∈ range m, elementarySymmetric s z r‖ ≤
      elementarySymmetric s (fun i => ‖z i‖) m :=
  norm_productRemainder_le s z m hz

end Norm

end LambertDigits.Averages
