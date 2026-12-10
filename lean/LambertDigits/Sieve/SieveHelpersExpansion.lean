import LambertDigits.Arithmetic.Model.ModelBandExpansion
import LambertDigits.Arithmetic.Model.ModelAtomCount

/-!
# Uniform finite error transfer for the band polynomials

The expansion permits arbitrary coefficients bounded in absolute value
by one. Thus the upper Bonferroni product and every individual Hooley
correction term are controlled by the same subset count and divisor sum.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve.RelativeSieve

open LambertDigits.Arithmetic.Model.ModelBandExpansion

set_option backward.isDefEq.respectTransparency false

/-- A band polynomial with freely chosen finite coefficients. -/
def bandTest {J A : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ) (c : J → Finset A → ℝ) (hit : A → Prop) : ℝ :=
  ∏ j, ∑ S ∈ partialSelection (P j) (k j), c j S * allHits S hit

/-- Its independent subset mean. -/
def bandReference {J A : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ) (c : J → Finset A → ℝ) (q : A → ℝ) : ℝ :=
  ∏ j, ∑ S ∈ partialSelection (P j) (k j), c j S * ∏ p ∈ S, q p

/-- Expanding the actual band polynomial; the hit indicators are combined
using the union. -/
theorem bandTest_expansion {J A : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ) (c : J → Finset A → ℝ) (hit : A → Prop) :
    bandTest P k c hit =
      ∑ S ∈ bandSelection P k, (∏ j, c j (S j)) * allHits (bandUnion S) hit := by
  unfold bandTest
  rw [Finset.prod_univ_sum]
  change (∑ S ∈ bandSelection P k, ∏ j, c j (S j) * allHits (S j) hit) = _
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_mul_distrib, ← all_hits_band_union]

/-- Disjoint bands also factor the independent subset means. -/
theorem band_reference_expansion {J A : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ) (c : J → Finset A → ℝ) (q : A → ℝ)
    (hdis : Pairwise (fun i j => Disjoint (P i) (P j))) :
    bandReference P k c q =
      ∑ S ∈ bandSelection P k, (∏ j, c j (S j)) * ∏ p ∈ bandUnion S, q p := by
  unfold bandReference
  rw [Finset.prod_univ_sum]
  change (∑ S ∈ bandSelection P k, ∏ j, c j (S j) * ∏ p ∈ S j, q p) = _
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_mul_distrib]
  congr 1
  symm
  apply Finset.prod_biUnion
  intro i hi j hj hij
  exact (hdis hij).mono
    ((mem_band_selection P k S).mp hS i).1 ((mem_band_selection P k S).mp hS j).1

/-- The absolute value of the expanded coefficient remains at most one. -/
theorem band_coefficient_abs_le {J A : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ) (c : J → Finset A → ℝ)
    (hc : ∀ j, ∀ S ∈ partialSelection (P j) (k j), |c j S| ≤ 1)
    (S : J → Finset A) (hS : S ∈ bandSelection P k) :
    |∏ j, c j (S j)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _)
    (fun j _ => hc j (S j) ((mem_partial_selection _ _ _).mpr
      ((mem_band_selection P k S).mp hS j)))

/-- Every quantitative subset comparison transfers to the entire band
polynomial. X is an arbitrary real comparison value, such as N/Q. -/
theorem band_test_sum_error {J A Ω : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ) (c : J → Finset A → ℝ)
    (q : A → ℝ) (I : Finset Ω) (hit : Ω → A → Prop) (X D : ℝ)
    (w : Finset A → ℝ)
    (hdis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hc : ∀ j, ∀ S ∈ partialSelection (P j) (k j), |c j S| ≤ 1)
    (hcnt : ∀ S ∈ bandSelection P k,
      |(∑ n ∈ I, allHits (bandUnion S) (hit n)) -
        X * ∏ p ∈ bandUnion S, q p| ≤ w (bandUnion S))
    (hweight : (∑ S ∈ bandSelection P k, w (bandUnion S)) ≤ D) :
    |(∑ n ∈ I, bandTest P k c (hit n)) - X * bandReference P k c q| ≤ D := by
  simp_rw [bandTest_expansion]
  rw [band_reference_expansion P k c q hdis, Finset.sum_comm,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ hweight
  apply Finset.sum_le_sum
  intro S hS
  rw [← Finset.mul_sum]
  have he : (∏ j, c j (S j)) * (∑ n ∈ I, allHits (bandUnion S) (hit n)) -
      X * ((∏ j, c j (S j)) * ∏ p ∈ bandUnion S, q p) =
      (∏ j, c j (S j)) * ((∑ n ∈ I, allHits (bandUnion S) (hit n)) -
        X * ∏ p ∈ bandUnion S, q p) := by ring
  rw [he, abs_mul]
  calc
    _ ≤ 1 * |(∑ n ∈ I, allHits (bandUnion S) (hit n)) -
        X * ∏ p ∈ bandUnion S, q p| :=
      mul_le_mul_of_nonneg_right (band_coefficient_abs_le P k c hc S hS) (abs_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using hcnt S hS

/-- The divisor sum majorant for arbitrary distinct prime subsets. -/
theorem prime_subsets_weight_le (E : Finset (Finset ℕ)) (r : ℕ) (x : ℝ)
    (hr : 1 ≤ r) (hx : 1 ≤ x)
    (hprime : ∀ S ∈ E, ∀ p ∈ S, p.Prime)
    (hcap : ∀ S ∈ E, ((∏ p ∈ S, p : ℕ) : ℝ) ≤ x) :
    (∑ S ∈ E, (r : ℝ) ^ S.card) ≤ x * (1 + Real.log x) ^ (r - 1) := by
  let core : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
  have hf (S : Finset ℕ) (hS : S ∈ E) : (core S).primeFactors = S :=
    Nat.primeFactors_prod (hprime S hS)
  have hinj : ∀ S ∈ E, ∀ T ∈ E, core S = core T → S = T := by
    intro S hS T hT h
    rw [← hf S hS, ← hf T hT, h]
  have hsub : E.image core ⊆ Icc 1 ⌊x⌋₊ := by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_Icc.mpr
      ⟨Finset.prod_pos (fun p hp => (hprime S hS p hp).pos), Nat.le_floor (hcap S hS)⟩
  have homega (n : ℕ) : LambertDigits.Arithmetic.Model.omega n = n.primeFactors.card := by
    simp only [LambertDigits.Arithmetic.Model.omega, ArithmeticFunction.cardDistinctFactors_apply,
      Nat.primeFactors, List.card_toFinset]
  calc
    _ = ∑ S ∈ E, (r : ℝ) ^ LambertDigits.Arithmetic.Model.omega (core S) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [homega, hf S hS]
    _ = ∑ d ∈ E.image core, (r : ℝ) ^ LambertDigits.Arithmetic.Model.omega d :=
      (Finset.sum_image (f := fun d : ℕ => (r : ℝ) ^ LambertDigits.Arithmetic.Model.omega d) hinj).symm
    _ ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, (r : ℝ) ^ LambertDigits.Arithmetic.Model.omega d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    _ ≤ _ := LambertDigits.Arithmetic.Model.ModelAtomCount.omega_power_sum_real_le r x hr hx

/-- Distinctness of the band unions removes all possible multiplicity. -/
theorem band_selection_weight_le {J : Type*} [Fintype J]
    (P : J → Finset ℕ) (k : J → ℕ) (r : ℕ) (x : ℝ)
    (hr : 1 ≤ r) (hx : 1 ≤ x)
    (hdis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hcap : ∀ S ∈ bandSelection P k,
      ((∏ p ∈ bandUnion S, p : ℕ) : ℝ) ≤ x) :
    (∑ S ∈ bandSelection P k, (r : ℝ) ^ (bandUnion S).card) ≤
      x * (1 + Real.log x) ^ (r - 1) := by
  rw [← Finset.sum_image (f := fun S : Finset ℕ => (r : ℝ) ^ S.card)
    (band_union_inj_on P k hdis)]
  apply prime_subsets_weight_le _ r x hr hx
  · intro S hS p hp
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    have hp' : ∃ j : J, p ∈ T j := by
      simpa only [bandUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] using hp
    obtain ⟨j, hpj⟩ := hp'
    exact hprime j p (((mem_band_selection P k T).mp hT j).1 hpj)
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    exact hcap T hT

end LambertDigits.Sieve.RelativeSieve
