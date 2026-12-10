/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedDilation
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ComplexPartialProfiles
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PartialCenteringSum

/-! # Centering with phases and a numerical progression residue class
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical

noncomputable def tuplePhasedPartialProfile {J : ℕ} (P : Fin J → Finset ℕ)
    (I : Finset (Fin J)) (q : ℕ) (eligible : ℕ → ℕ → Prop)
    (f g : ℕ → ℂ) (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) : ℂ :=
  ∑ x : (j : Fin J) → P j,
    if eligible (∏ j, (x j).val) q then
      ((∏ i : I, (x i).val : ℕ) : ℂ)⁻¹ *
        (natDivisibilityIndicator (q * ∏ j : {j // j ∉ I}, (x j).val) n *
          phasedProgressionPair f g l b (q * ∏ j, (x j).val) h n)
    else 0

noncomputable def tuplePhasedCenteredProfile {J : ℕ} (P : Fin J → Finset ℕ)
    (q : ℕ) (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) : ℂ :=
  ∑ x : (j : Fin J) → P j,
    if eligible (∏ j, (x j).val) q then
      natDivisibilityIndicator q n *
        (centeredTuple (∏ j, (x j).val).primeFactors (n : ℤ) : ℂ) *
        phasedProgressionPair f g l b (q * ∏ j, (x j).val) h n
    else 0

lemma tuplePhasedCenteredProfile_expansion {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) :
    tuplePhasedCenteredProfile P q eligible f g l b h n =
      ∑ I ∈ (univ : Finset (Fin J)).powerset,
        (-1 : ℂ) ^ I.card * tuplePhasedPartialProfile P I q eligible f g l b h n := by
  simp only [tuplePhasedCenteredProfile, tuplePhasedPartialProfile, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases he : eligible (∏ j, (x j).val) q
  · simp only [he, ite_true]
    rw [centeredTuple_nat_eq P hprime hdisjoint]
    have hx := tuple_center_padding_expansion (fun j => (x j).val)
      (fun j => hprime j _ (x j).property) (selectedPrimeValues_injective x hdisjoint)
      q n (fun j => hcop j _ (x j).property)
      (phasedProgressionPair f g l b (q * ∏ j, (x j).val) h n)
    apply hx.trans
    apply sum_congr rfl
    intro I _
    ring
  · simp only [he, ite_false, mul_zero, sum_const_zero]

lemma tuplePhasedCenteredProfile_nonraw {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) :
    tuplePhasedCenteredProfile P q eligible f g l b h n -
        tuplePhasedPartialProfile P ∅ q eligible f g l b h n =
      ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ I.card * tuplePhasedPartialProfile P I q eligible f g l b h n := by
  rw [tuplePhasedCenteredProfile_expansion P hprime hdisjoint q hcop eligible f g l b h n]
  let H : Finset (Fin J) → ℂ := fun I =>
    (-1 : ℂ) ^ I.card * tuplePhasedPartialProfile P I q eligible f g l b h n
  have he : (univ : Finset (Fin J)).powerset.filter Finset.Nonempty =
      (univ : Finset (Fin J)).powerset.erase ∅ := by
    ext I
    simp only [mem_filter, mem_erase, nonempty_iff_ne_empty]
    exact and_comm
  rw [he]
  change (∑ I ∈ (univ : Finset (Fin J)).powerset, H I) - _ =
    ∑ I ∈ (univ : Finset (Fin J)).powerset.erase ∅, H I
  rw [← sum_erase_add _ H (empty_mem_powerset _)]
  simp only [H, card_empty, pow_zero, one_mul, add_sub_cancel_right]

lemma tuplePhasedPartialProfile_reindex {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (I : Finset (Fin J)) (q : ℕ) (eligible : ℕ → ℕ → Prop)
    (f g : ℕ → ℂ) (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) :
    tuplePhasedPartialProfile P I q eligible f g l b h n =
      ∑ y : (j : {j // j ∉ I}) → P j,
        phasedPartialProfile f g l b (q * ∏ j, (y j).val)
          ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)) h n := by
  let H : ℕ → ℕ → ℂ := fun t z =>
    if eligible (t * z) q then (z : ℂ)⁻¹ *
      (natDivisibilityIndicator (q * t) n *
        phasedProgressionPair f g l b (q * t * z) h n) else 0
  have hs := primeTupleSlice_split_sum P I hprime hdisjoint H
  have hleft : tuplePhasedPartialProfile P I q eligible f g l b h n =
      ∑ x : (j : Fin J) → P j,
        H (∏ j : {j // j ∉ I}, (x j).val) (∏ i : I, (x i).val) := by
    apply sum_congr rfl
    intro x _
    have he : (∏ j : {j // j ∉ I}, (x j).val) * (∏ i : I, (x i).val) =
        ∏ j, (x j).val := by
      have hI := prod_coe_sort I (fun j : Fin J => (x j).val)
      have hIc := (prod_subtype (p := fun j : Fin J => j ∉ I) (F := inferInstance)
        (univ \ I) (by simp) (fun j : Fin J => (x j).val)).symm
      rw [hI, hIc, ← prod_union sdiff_disjoint, sdiff_union_of_subset (subset_univ I)]
    dsimp only [H]
    simp only [mul_assoc, he]
  rw [hleft, hs]
  apply sum_congr rfl
  intro y _
  rw [phasedPartialProfile, mul_sum, sum_filter]
  apply sum_congr rfl
  intro z _
  dsimp only [H]
  split_ifs
  · simp only [mul_assoc]
    ring
  · simp

/-- The arithmetic extraction consumes local unit powers only on the
retained dilation q*d'. The removed product z merely has to be positive. -/
theorem tuplePhasedPartialProfile_prefix {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (I : Finset (Fin J)) (q : ℕ) (hq : 0 < q) (eligible : ℕ → ℕ → Prop)
    (f g : ℕ → ℂ) (hf : UnitBoundedMultiplicative f)
    (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (h X : ℕ)
    (hunit : ∀ y : (j : {j // j ∉ I}) → P j,
      IsUnit ((q * ∏ j, (y j).val : ℕ) : ZMod l))
    (hflocal : ∀ y : (j : {j // j ∉ I}) → P j,
      LocalUnitPowers f (q * ∏ j, (y j).val))
    (hglocal : ∀ y : (j : {j // j ∉ I}) → P j,
      LocalUnitPowers g (q * ∏ j, (y j).val)) :
    positivePrefix (tuplePhasedPartialProfile P I q eligible f g l b h) X =
      ∑ y : (j : {j // j ∉ I}) → P j,
        positivePrefix (phasedRoughProfile f g l b
          ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)) h)
          (X / (q * ∏ j, (y j).val)) := by
  simp only [positivePrefix, tuplePhasedPartialProfile_reindex P hprime hdisjoint]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact phasedPartialProfile_prefix f g hf hg l b _ _ h X
    (Nat.mul_pos hq (prod_pos fun j _ => (hprime j _ (y j).property).pos))
    (fun z hz => primeTupleSlice_pos P I hprime (mem_filter.mp hz).1)
    (hunit y) (hflocal y) (hglocal y)

theorem tuplePhasedPartialProfile_real_prefix {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (I : Finset (Fin J)) (q : ℕ) (hq : 0 < q) (eligible : ℕ → ℕ → Prop)
    (f g : ℕ → ℂ) (hf : UnitBoundedMultiplicative f)
    (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ)
    (hunit : ∀ y : (j : {j // j ∉ I}) → P j,
      IsUnit ((q * ∏ j, (y j).val : ℕ) : ZMod l))
    (hflocal : ∀ y : (j : {j // j ∉ I}) → P j,
      LocalUnitPowers f (q * ∏ j, (y j).val))
    (hglocal : ∀ y : (j : {j // j ∉ I}) → P j,
      LocalUnitPowers g (q * ∏ j, (y j).val))
    (T : ℝ) (hT : 0 < T) :
    positivePrefix (tuplePhasedPartialProfile P I q eligible f g l b h) ⌊T⌋₊ / (T : ℂ) =
      ∑ y : (j : {j // j ∉ I}) → P j,
        (1 / ((q * ∏ j, (y j).val : ℕ) : ℂ)) *
          (positivePrefix (phasedRoughProfile f g l b
            ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)) h)
            ⌊T / (q * ∏ j, (y j).val : ℕ)⌋₊ /
            ((T / (q * ∏ j, (y j).val : ℕ) : ℝ) : ℂ)) := by
  rw [tuplePhasedPartialProfile_prefix P hprime hdisjoint I q hq eligible f g hf hg
    l b h _ hunit hflocal hglocal, sum_div]
  apply sum_congr rfl
  intro y _
  have hu : 0 < q * ∏ j : {j // j ∉ I}, (y j).val :=
    Nat.mul_pos hq (prod_pos fun (j : {j // j ∉ I}) _ =>
      (hprime j.val _ (y j).property).pos)
  exact phased_real_divisor_denominator _ (q * ∏ j : {j // j ∉ I}, (y j).val)
    hu T hT

lemma tuplePhasedPartialProfile_empty {J : ℕ} (P : Fin J → Finset ℕ)
    (q : ℕ) (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) :
    tuplePhasedPartialProfile P ∅ q eligible f g l b h n =
      ∑ x : (j : Fin J) → P j,
        if eligible (∏ j, (x j).val) q then
          natDivisibilityIndicator (q * ∏ j, (x j).val) n *
            phasedProgressionPair f g l b (q * ∏ j, (x j).val) h n
        else 0 := by
  unfold tuplePhasedPartialProfile
  apply sum_congr rfl
  intro x _
  have he : (∏ j : {j // j ∉ (∅ : Finset (Fin J))}, (x j).val) =
      ∏ j, (x j).val := (prod_subtype univ (by simp) (fun j => (x j).val)).symm
  simp only [Fintype.prod_empty, Nat.cast_one, inv_one, one_mul, he]

end LambertDigits.Correlation.Construction
