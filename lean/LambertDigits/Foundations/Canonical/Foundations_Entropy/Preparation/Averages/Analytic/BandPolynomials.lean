import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.SymmetricBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Distinct monomials in disjoint prime bands

The products of bandwise truncations in Lemma have no repeated monomials.
The proof uses disjoint finite sets, independently of primality or residue models.
-/

open Finset

namespace LambertDigits.Averages

open Classical in
/-- The global monomial family obtained by choosing one local monomial in each
band, as in the two polynomial expressions of Lemma.
-/
noncomputable def bandMonomialFamily {ι κ : Type*} [Fintype ι]
    (A : ι → Finset (Finset κ)) : Finset (Finset κ) :=
  (Fintype.piFinset A).image (fun e => univ.biUnion e)

/-- Disjoint bands recover each local choice from the union of all choices.
-/
theorem mem_bandChoice_of_mem_biUnion {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (I e : ι → Finset κ) (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    (he : ∀ i, e i ⊆ I i) {j : ι} {p : κ} (hp : p ∈ I j)
    (hu : p ∈ univ.biUnion e) : p ∈ e j := by
  obtain ⟨k, _, hpk⟩ := mem_biUnion.mp hu
  by_cases hkj : k = j
  · simpa only [hkj] using hpk
  · exact (disjoint_left.mp (hdisj hkj) (he k hpk) hp).elim

open Classical in
/-- Different tuples of choices in disjoint bands give different global
monomials. This is the multiplicity-one fact used in Lemma.
-/
theorem bandChoice_union_injOn {ι κ : Type*} [Fintype ι]
    (I : ι → Finset κ) (A : ι → Finset (Finset κ))
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    (hA : ∀ i E, E ∈ A i → E ⊆ I i) :
    Set.InjOn (fun e : ι → Finset κ => univ.biUnion e) (Fintype.piFinset A) := by
  intro e he f hf hef
  change univ.biUnion e = univ.biUnion f at hef
  have heI : ∀ i, e i ⊆ I i := fun i => hA i _ (Fintype.mem_piFinset.mp he i)
  have hfI : ∀ i, f i ⊆ I i := fun i => hA i _ (Fintype.mem_piFinset.mp hf i)
  funext i
  apply Subset.antisymm
  · intro p hp
    apply mem_bandChoice_of_mem_biUnion I f hdisj hfI (heI i hp)
    rw [← hef]
    exact mem_biUnion.mpr ⟨i, mem_univ _, hp⟩
  · intro p hp
    apply mem_bandChoice_of_mem_biUnion I e hdisj heI (hfI i hp)
    rw [hef]
    exact mem_biUnion.mpr ⟨i, mem_univ _, hp⟩

open Classical in
/-- Expanding products of band polynomials produces each global monomial once.
-/
theorem prod_bandPolynomials_eq_sum {ι κ R : Type*} [Fintype ι] [CommSemiring R]
    (I : ι → Finset κ) (A : ι → Finset (Finset κ))
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    (hA : ∀ i E, E ∈ A i → E ⊆ I i) (z : κ → R) :
    (∏ i, ∑ E ∈ A i, ∏ p ∈ E, z p) =
      ∑ E ∈ bandMonomialFamily A, ∏ p ∈ E, z p := by
  rw [prod_univ_sum, bandMonomialFamily, sum_image (bandChoice_union_injOn I A hdisj hA)]
  refine sum_congr rfl fun e he => ?_
  have hsub : ∀ i, e i ⊆ I i := fun i => hA i _ (Fintype.mem_piFinset.mp he i)
  symm
  apply prod_biUnion
  intro i _ j _ hij
  exact (hdisj hij).mono (hsub i) (hsub j)

open Classical in
/-- Monomials of degree strictly below the truncation degree in one band.
-/
noncomputable def lowerMonomials {κ : Type*} (s : Finset κ) (m : ℕ) : Finset (Finset κ) :=
  s.powerset.filter fun E => E.card < m

open Classical in
/-- The constant monomial and the degree-`m` remainder monomials in one band.
-/
noncomputable def remainderMonomials {κ : Type*} (s : Finset κ) (m : ℕ) :
    Finset (Finset κ) := insert ∅ (s.powersetCard m)

open Classical in
/-- Each lower-degree monomial is supported in its band.
-/
theorem lowerMonomials_subset_powerset {κ : Type*} (s : Finset κ) (m : ℕ) :
    lowerMonomials s m ⊆ s.powerset := filter_subset _ _

open Classical in
/-- Each remainder monomial is supported in its band.
-/
theorem remainderMonomials_subset_powerset {κ : Type*} (s : Finset κ) (m : ℕ) :
    remainderMonomials s m ⊆ s.powerset := by
  intro E hE
  rcases mem_insert.mp hE with rfl | hE
  · exact mem_powerset.mpr (empty_subset _)
  · exact mem_powerset.mpr (mem_powersetCard.mp hE).1

open Classical in
/-- The truncation polynomial is a sum over its distinct lower-degree monomials.
-/
theorem sum_lowerMonomials_eq {κ R : Type*} [CommSemiring R]
    (s : Finset κ) (m : ℕ) (z : κ → R) :
    (∑ E ∈ lowerMonomials s m, ∏ p ∈ E, z p) =
      ∑ r ∈ range m, elementarySymmetric s z r := by
  unfold lowerMonomials elementarySymmetric
  simp only [powersetCard_eq_filter]
  symm
  simpa only [mem_range] using
    sum_fiberwise_eq_sum_filter s.powerset (range m) Finset.card (fun E => ∏ p ∈ E, z p)

open Classical in
/-- The remainder envelope is a sum of distinct monomials when the degree is
positive, as it is in Lemma.
-/
theorem sum_remainderMonomials_eq {κ R : Type*} [CommSemiring R]
    (s : Finset κ) (m : ℕ) (hm : 0 < m) (z : κ → R) :
    (∑ E ∈ remainderMonomials s m, ∏ p ∈ E, z p) =
      1 + elementarySymmetric s z m := by
  have he : (∅ : Finset κ) ∉ s.powersetCard m := by
    simp only [mem_powersetCard, empty_subset, card_empty, true_and]
    omega
  simp only [remainderMonomials, sum_insert he, prod_empty, elementarySymmetric]

open Classical in
/-- Retained truncation monomials have degree at most the designated band degree.
-/
theorem card_le_of_mem_lowerMonomials {κ : Type*} (s : Finset κ) (m : ℕ)
    {E : Finset κ} (hE : E ∈ lowerMonomials s m) : E.card ≤ m :=
  (mem_filter.mp hE).2.le

open Classical in
/-- Remainder-envelope monomials also obey the designated band degree bound.
-/
theorem card_le_of_mem_remainderMonomials {κ : Type*} (s : Finset κ) (m : ℕ)
    {E : Finset κ} (hE : E ∈ remainderMonomials s m) : E.card ≤ m := by
  rcases mem_insert.mp hE with rfl | hE
  · exact Nat.zero_le _
  · exact (mem_powersetCard.mp hE).2.le

/-- Product perturbations of unit-bounded factors are controlled by the product
of one plus the local error bounds (Lemma, the band telescoping estimate).
-/
theorem norm_prod_sub_prod_le_prod_one_add {ι R : Type*} [NormedCommRing R]
    [NormOneClass R] (s : Finset ι) (U P : ι → R) (r : ι → ℝ)
    (hU : ∀ i ∈ s, ‖U i‖ ≤ 1) (hr : ∀ i ∈ s, 0 ≤ r i)
    (herr : ∀ i ∈ s, ‖U i - P i‖ ≤ r i) :
    ‖(∏ i ∈ s, U i) - ∏ i ∈ s, P i‖ ≤ (∏ i ∈ s, (1 + r i)) - 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hsU := fun i hi => hU i (mem_insert_of_mem hi)
    have hsr := fun i hi => hr i (mem_insert_of_mem hi)
    have hse := fun i hi => herr i (mem_insert_of_mem hi)
    have hP : ∀ i ∈ s, ‖P i‖ ≤ 1 + r i := by
      intro i hi
      calc
        ‖P i‖ = ‖U i - (U i - P i)‖ := by congr 1; abel
        _ ≤ ‖U i‖ + ‖U i - P i‖ := norm_sub_le _ _
        _ ≤ 1 + r i := add_le_add (hsU i hi) (hse i hi)
    have hprodP : ‖∏ i ∈ s, P i‖ ≤ ∏ i ∈ s, (1 + r i) :=
      (Finset.norm_prod_le _ _).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) hP)
    rw [prod_insert ha, prod_insert ha, prod_insert ha]
    calc
      ‖U a * (∏ i ∈ s, U i) - P a * ∏ i ∈ s, P i‖ =
          ‖U a * ((∏ i ∈ s, U i) - ∏ i ∈ s, P i) +
            (U a - P a) * ∏ i ∈ s, P i‖ := by congr 1; ring
      _ ≤ ‖U a‖ * ‖(∏ i ∈ s, U i) - ∏ i ∈ s, P i‖ +
          ‖U a - P a‖ * ‖∏ i ∈ s, P i‖ := by
        exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * ((∏ i ∈ s, (1 + r i)) - 1) +
          r a * (∏ i ∈ s, (1 + r i)) := by
        exact add_le_add
          (mul_le_mul (hU a (mem_insert_self _ _)) (ih hsU hsr hse)
            (norm_nonneg _) (by norm_num))
          (mul_le_mul (herr a (mem_insert_self _ _)) hprodP
            (norm_nonneg _) (hr a (mem_insert_self _ _)))
      _ = (1 + r a) * (∏ i ∈ s, (1 + r i)) - 1 := by ring

open Classical in
/-- A degree bound in every band bounds the modulus of every global monomial.
-/
theorem prod_le_of_mem_bandMonomialFamily {ι κ : Type*} [Fintype ι]
    (I : ι → Finset κ) (A : ι → Finset (Finset κ))
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    (m : ι → ℕ) (q : κ → ℝ) (y : ι → ℝ)
    (hq : ∀ p, 0 ≤ q p) (hy : ∀ i, 1 ≤ y i)
    (hA : ∀ i E, E ∈ A i → E ⊆ I i ∧ E.card ≤ m i)
    (hbound : ∀ i p, p ∈ I i → q p ≤ y i)
    {E : Finset κ} (hE : E ∈ bandMonomialFamily A) :
    (∏ p ∈ E, q p) ≤ ∏ i, y i ^ m i := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hE
  have hlocal (i) := hA i (e i) (Fintype.mem_piFinset.mp he i)
  rw [prod_biUnion (show Set.PairwiseDisjoint (↑(univ : Finset ι)) e from
    fun i _ j _ hij => (hdisj hij).mono (hlocal i).1 (hlocal j).1)]
  apply prod_le_prod₀ (fun i _ => prod_nonneg fun p _ => hq p)
  intro i _
  calc
    (∏ p ∈ e i, q p) ≤ ∏ _p ∈ e i, y i :=
      prod_le_prod₀ (fun p _ => hq p) (fun p hp => hbound i p ((hlocal i).1 hp))
    _ = y i ^ (e i).card := prod_const _
    _ ≤ y i ^ m i := pow_le_pow_right₀ (hy i) (hlocal i).2

open Classical in
/-- Combining the single-band algebraic remainder with the product telescope
bounds the complete band truncation.
-/
theorem norm_prod_sub_bandTruncation_le {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [NormedCommRing R] [NormOneClass R]
    (I : ι → Finset κ) (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    (hcover : univ.biUnion I = univ) (m : ι → ℕ) (z : κ → R)
    (hz : ∀ p, ‖1 + z p‖ ≤ 1) :
    ‖(∏ p, (1 + z p)) - ∏ i, ∑ r ∈ range (m i), elementarySymmetric (I i) z r‖ ≤
      (∏ i, (1 + elementarySymmetric (I i) (fun p => ‖z p‖) (m i))) - 1 := by
  have hprod : (∏ i, ∏ p ∈ I i, (1 + z p)) = ∏ p, (1 + z p) := by
    rw [← prod_biUnion (show Set.PairwiseDisjoint (↑(univ : Finset ι)) I from
      fun i _ j _ hij => hdisj hij), hcover]
  rw [← hprod]
  apply norm_prod_sub_prod_le_prod_one_add
  · intro i _
    calc
      ‖∏ p ∈ I i, (1 + z p)‖ ≤ ∏ p ∈ I i, ‖1 + z p‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ _p ∈ I i, (1 : ℝ) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hz p)
      _ = 1 := by simp
  · intro i _
    exact elementarySymmetric_nonneg (I i) _ _ (fun p _ => norm_nonneg (z p))
  · intro i _
    exact norm_prod_sub_sum_elementarySymmetric_le (I i) z (m i) (fun p _ => hz p)

end LambertDigits.Averages
