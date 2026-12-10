import LambertDigits.Arithmetic.Model.ModelBonferroni
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Exact finite expansion of the band polynomials

The hit condition may be any predicate.
Binomial moments and Bonferroni sums expand exactly into subset
indicators. Products over finitely many bands are represented as
sums over tuples of subsets. For disjoint bands, the union determines
the entire tuple uniquely.

No arithmetic sieve theorem or reading field core contract is used.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelBandExpansion

set_option backward.isDefEq.respectTransparency false

def hitsCount {A : Type*} (P : Finset A) (hit : A → Prop) : ℕ :=
  (P.filter hit).card

def allHits {A : Type*} (S : Finset A) (hit : A → Prop) : ℝ :=
  if ∀ p ∈ S, hit p then 1 else 0

/-- A selection of k hit indices is exactly a k-element subset on
    which every hit condition holds. -/
theorem choose_expansion {A : Type*} (P : Finset A) (hit : A → Prop) (k : ℕ) :
    ((hitsCount P hit).choose k : ℝ) =
      ∑ S ∈ P.powersetCard k, allHits S hit := by
  have hset : (P.filter hit).powersetCard k =
      (P.powersetCard k).filter (fun S => ∀ p ∈ S, hit p) := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1, hcard⟩,
        fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
    · rintro ⟨⟨hsub, hcard⟩, hall⟩
      exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hsub hp, hall p hp⟩, hcard⟩
  have hc := congrArg Finset.card hset
  rw [Finset.card_powersetCard] at hc
  calc
    _ = (((P.powersetCard k).filter (fun S => ∀ p ∈ S, hit p)).card : ℝ) := by
      exact_mod_cast hc
    _ = _ := by
      rw [Finset.natCast_card_filter]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases h : ∀ p ∈ S, hit p <;> simp [allHits, h]

def partialSelection {A : Type*} (P : Finset A) (k : ℕ) : Finset (Finset A) :=
  P.powerset.filter (fun S => S.card ≤ k)

@[simp] theorem mem_partial_selection {A : Type*} (P S : Finset A) (k : ℕ) :
    S ∈ partialSelection P k ↔ S ⊆ P ∧ S.card ≤ k := by
  simp [partialSelection]

/-- The exact Bonferroni expansion; the identity does not require even order. -/
theorem U_expansion {A : Type*} (P : Finset A) (hit : A → Prop) (k : ℕ) :
    ModelBonferroni.U k (hitsCount P hit) =
      ∑ S ∈ partialSelection P k, (-1 : ℝ) ^ S.card * allHits S hit := by
  unfold ModelBonferroni.U
  simp_rw [choose_expansion, Finset.mul_sum]
  calc
    _ = ∑ h ∈ Finset.range (k + 1), ∑ S ∈ P.powersetCard h,
        (-1 : ℝ) ^ S.card * allHits S hit := by
      apply Finset.sum_congr rfl
      intro h hh
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    _ = _ := by
      have h := Finset.sum_fiberwise_eq_sum_filter P.powerset (Finset.range (k + 1))
        Finset.card (fun S => (-1 : ℝ) ^ S.card * allHits S hit)
      simpa only [← Finset.powersetCard_eq_filter, Finset.mem_range,
        Nat.lt_succ_iff, partialSelection] using h

def bandSelection {J A : Type*} [Fintype J] (P : J → Finset A) (k : J → ℕ) :
    Finset (J → Finset A) :=
  Fintype.piFinset (fun j => partialSelection (P j) (k j))

@[simp] theorem mem_band_selection {J A : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ) (S : J → Finset A) :
    S ∈ bandSelection P k ↔ ∀ j, S j ⊆ P j ∧ (S j).card ≤ k j := by
  simp [bandSelection]

/-- Complete finite expansion, including for overlapping bands. -/
theorem band_product_expansion {J A : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ) (hit : A → Prop) :
    (∏ j, ModelBonferroni.U (k j) (hitsCount (P j) hit)) =
      ∑ S ∈ bandSelection P k,
        ∏ j, (-1 : ℝ) ^ (S j).card * allHits (S j) hit := by
  simp_rw [U_expansion]
  exact Finset.prod_univ_sum (fun j => partialSelection (P j) (k j))
    (fun j S => (-1 : ℝ) ^ S.card * allHits S hit)

def bandUnion {J A : Type*} [Fintype J] (S : J → Finset A) : Finset A :=
  univ.biUnion S

/-- Intersection with a fixed band reconstructs its selected subset. -/
theorem band_union_inter {J A : Type*} [Fintype J]
    (P S : J → Finset A) (hdis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hsub : ∀ j, S j ⊆ P j) (j : J) :
    bandUnion S ∩ P j = S j := by
  ext a
  constructor
  · intro ha
    obtain ⟨haU, haP⟩ := Finset.mem_inter.mp ha
    obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp haU
    by_cases hij : i = j
    · subst i
      exact hai
    · exact False.elim (Finset.disjoint_left.mp (hdis hij) (hsub i hai) haP)
  · intro ha
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha⟩, hsub j ha⟩

/-- On the allowed tuples of disjoint bands, taking the union loses
    no information; in particular, no repeated coefficients arise. -/
theorem band_union_inj_on {J A : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ)
    (hdis : Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn (bandUnion (J := J) (A := A)) (↑(bandSelection P k) : Set (J → Finset A)) := by
  intro S hS T hT heq
  have hsubS : ∀ j, S j ⊆ P j := fun j => ((mem_band_selection P k S).mp hS j).1
  have hsubT : ∀ j, T j ⊆ P j := fun j => ((mem_band_selection P k T).mp hT j).1
  funext j
  rw [← band_union_inter P S hdis hsubS j,
    ← band_union_inter P T hdis hsubT j, heq]

theorem band_union_card {J A : Type*} [Fintype J]
    (P S : J → Finset A) (hdis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hsub : ∀ j, S j ⊆ P j) :
    (bandUnion S).card = ∑ j, (S j).card := by
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact (hdis hij).mono (hsub i) (hsub j)

theorem all_hits_band_union {J A : Type*} [Fintype J]
    (S : J → Finset A) (hit : A → Prop) :
    allHits (bandUnion S) hit = ∏ j, allHits (S j) hit := by
  unfold allHits
  rw [Fintype.prod_boole]
  have he : (∀ p ∈ bandUnion S, hit p) ↔ ∀ j, ∀ p ∈ S j, hit p := by
    constructor
    · intro h j p hp
      exact h p (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩)
    · intro h p hp
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
      exact h j p hpj
  simp only [he]

/-- A tuple term is exactly the signed indicator of its union. -/
theorem band_term_eq_union {J A : Type*} [Fintype J]
    (P S : J → Finset A) (hit : A → Prop)
    (hdis : Pairwise (fun i j => Disjoint (P i) (P j))) (hsub : ∀ j, S j ⊆ P j) :
    (∏ j, (-1 : ℝ) ^ (S j).card * allHits (S j) hit) =
      (-1 : ℝ) ^ (bandUnion S).card * allHits (bandUnion S) hit := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← band_union_card P S hdis hsub, ← all_hits_band_union]

/-- Expansion over distinct actual union sets, with coefficients
    exactly ±1 and no extra multiplicity. -/
theorem band_product_expansion_union {J A : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ) (hit : A → Prop)
    (hdis : Pairwise (fun i j => Disjoint (P i) (P j))) :
    (∏ j, ModelBonferroni.U (k j) (hitsCount (P j) hit)) =
      ∑ S ∈ (bandSelection P k).image bandUnion,
        (-1 : ℝ) ^ S.card * allHits S hit := by
  rw [band_product_expansion, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro S hS
    exact band_term_eq_union P S hit hdis
      (fun j => ((mem_band_selection P k S).mp hS j).1)
  · exact band_union_inj_on P k hdis

#print axioms choose_expansion
#print axioms U_expansion
#print axioms band_product_expansion
#print axioms band_union_inj_on
#print axioms band_product_expansion_union

end LambertDigits.Arithmetic.Model.ModelBandExpansion
