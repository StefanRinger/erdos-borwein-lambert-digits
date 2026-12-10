/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedDilation
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.TruncatedPadding
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualPrimeFamily
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeSupplyScale

/-! A finite specialization of
`LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.RetainedDivisorMass`
from the same library (Apache-2.0).
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical

lemma phased_primeFactors_prod_subset {ι : Type*} [Fintype ι]
    (t : ι → ℕ) (S : Finset ℕ) (hprime : ∀ i, (t i).Prime)
    (hmem : ∀ i, t i ∈ S) : (∏ i, t i).primeFactors ⊆ S := by
  have hs (s : Finset ι) : (∏ i ∈ s, t i).primeFactors ⊆ S := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [prod_insert hi, Nat.primeFactors_mul (hprime i).ne_zero
          (prod_ne_zero_iff.mpr (fun k _ => (hprime k).ne_zero)),
          (hprime i).primeFactors]
        exact union_subset (singleton_subset_iff.mpr (hmem i)) ih
  exact hs univ

lemma phased_dilation_data (f : ℕ → ℂ) (L : ℝ)
    (hf : PowerOnReserveInterval L f) (S : Finset ℕ)
    (hS : ∀ p ∈ S, L < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L)
    (u l : ℕ) (hu : 0 < u) (hl : 0 < l) (hlL : (l : ℝ) ≤ L)
    (hsub : u.primeFactors ⊆ S) :
    LocalUnitPowers f u ∧ IsUnit (u : ZMod l) := by
  refine ⟨powerOnReserveInterval_local hf u (fun p hp => hS p (hsub hp)), ?_⟩
  apply (ZMod.isUnit_iff_coprime u l).mpr
  apply Nat.coprime_of_dvd
  intro p hp hpu hpl
  have hpS := hsub (hp.mem_primeFactors hpu hu.ne')
  have hple : (p : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.le_of_dvd hl hpl
  exact (not_lt_of_ge (hple.trans hlL)) (hS p hpS).1

lemma phased_product_dilation_data {ι : Type*} [Fintype ι]
    (f : ℕ → ℂ) (L : ℝ) (hf : PowerOnReserveInterval L f)
    (S : Finset ℕ) (hS : ∀ p ∈ S, L < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L)
    (q : ℕ) (hq : 0 < q) (hqS : q.primeFactors ⊆ S)
    (t : ι → ℕ) (ht : ∀ i, (t i).Prime) (htS : ∀ i, t i ∈ S)
    (l : ℕ) (hl : 0 < l) (hlL : (l : ℝ) ≤ L) :
    0 < q * ∏ i, t i ∧
      LocalUnitPowers f (q * ∏ i, t i) ∧
      IsUnit ((q * ∏ i, t i : ℕ) : ZMod l) := by
  have hp : 0 < ∏ i, t i := prod_pos (fun i _ => (ht i).pos)
  have hu := Nat.mul_pos hq hp
  refine ⟨hu, phased_dilation_data f L hf S hS _ l hu hl hlL ?_⟩
  rw [Nat.primeFactors_mul hq.ne' hp.ne']
  exact union_subset hqS (phased_primeFactors_prod_subset t S ht htS)

lemma phased_truncated_supply_bounds (L A W : ℝ) (J : ℕ)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hend : primeSupplyEndpoint A W J ≤ L) :
    ∀ p ∈ centeredPrimePool (sievePrimesUpTo L) A W J ∪
      paddingPrimeSupply (sievePrimesUpTo L) L,
      L < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L := by
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · refine ⟨?_, (centeredPrimePool_bounds _ A W L J hA hW hend hp).2⟩
    obtain ⟨j, hj⟩ := mem_primeTuplePool.mp hp
    have hmem := centeredPrimeSupply_mem hj
    apply lt_of_not_ge
    intro hple
    apply hmem.2.2.1
    exact mem_filter.mpr
      ⟨mem_Iic.mpr ((Nat.le_floor_iff hL).mpr hple), hmem.1⟩
  · have hp' : p ∈ truncatedPaddingSupply L := by
      rwa [truncatedPaddingSupply_eq_deleted]
    exact ⟨truncatedPaddingSupply_lower hL hp', truncatedPaddingSupply_upper hp'⟩

/-- A selected family of columns includes both the full tuple and a
retained partial tuple. No nonemptiness of the omitted columns is used. -/
theorem phased_canonical_tuple_dilation_data (L W : ℝ)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (f : ℕ → ℂ) (hf : PowerOnReserveInterval L f)
    (l : ℕ) (hl : 0 < l) (hlL : (l : ℝ) ≤ L)
    (q M : ℕ)
    (hq : q ∈ boundedPaddingDivisors (paddingPrimeSupply (sievePrimesUpTo L) L) M)
    {ι : Type*} [Fintype ι] (k : ι → Fin (primeSupplyCount W L))
    (x : (i : ι) → centeredPrimeBands (sievePrimesUpTo L)
      (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) (k i)) :
    0 < q * ∏ i, (x i).val ∧
      LocalUnitPowers f (q * ∏ i, (x i).val) ∧
      IsUnit ((q * ∏ i, (x i).val : ℕ) : ZMod l) := by
  let A := L ^ (199 / 200 : ℝ)
  let J := primeSupplyCount W L
  let Q := paddingPrimeSupply (sievePrimesUpTo L) L
  let S := centeredPrimePool (sievePrimesUpTo L) A W J ∪ Q
  have hQ : ∀ p ∈ Q, p.Prime := fun _ hp => paddingPrimeSupply_prime hp
  have hqR : q ∈ retainedPrimeDivisors Q := (mem_filter.mp hq).1
  have hqp : 0 < q := retainedPrimeDivisor_pos Q hQ hqR
  apply phased_product_dilation_data f L hf S
    (phased_truncated_supply_bounds L A W J (zero_le_one.trans hL)
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
      (primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL))
    q hqp _ (fun i => (x i).val) _ _ l hl hlL
  · intro p hp
    exact mem_union_right _ (retainedPrimeDivisor_factors Q hQ hqR hp)
  · intro i
    exact centeredPrimeBands_prime _ _ _ _ (k i) _ (x i).property
  · intro i
    exact mem_union_left _ (mem_primeTuplePool.mpr ⟨k i, (x i).property⟩)

theorem phased_canonical_divisor_dilation_data (L W : ℝ)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (f : ℕ → ℂ) (hf : PowerOnReserveInterval L f)
    (l : ℕ) (hl : 0 < l) (hlL : (l : ℝ) ≤ L)
    (d q M : ℕ)
    (hd : d ∈ primeTupleDivisors (centeredPrimeBands (sievePrimesUpTo L)
      (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)))
    (hq : q ∈ boundedPaddingDivisors (paddingPrimeSupply (sievePrimesUpTo L) L) M) :
    0 < q * d ∧ LocalUnitPowers f (q * d) ∧ IsUnit ((q * d : ℕ) : ZMod l) := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  exact phased_canonical_tuple_dilation_data L W hL hW f hf l hl hlL q M hq id x

end LambertDigits.Correlation.Construction
