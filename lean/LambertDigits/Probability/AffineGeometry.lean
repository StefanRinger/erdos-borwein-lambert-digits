import LambertDigits.Probability.Count
import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The common affine list geometry of counterexamples 3.12 and 3.13

Sites and site values are `Fin q`; field arithmetic is performed in `ZMod q`.
A cell is a pair `(d,x)`, encoded in `Fin (q*q)` by `finProdFinEquiv`.
All statements about intersections quantify over hypothetical values.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

variable (q : ℕ) [Fact q.Prime]

/-- A fixed field encoding of the finite site alphabet. -/
def affineCoordinate : Fin q ≃ ZMod q := (ZMod.finEquiv q).toEquiv

/-- The zero row, independently of the representation of the finite alphabet. -/
def affineZero : Fin q := (affineCoordinate q).symm 0

@[simp] theorem affine_coordinate_zero : affineCoordinate q (affineZero q) = 0 := by
  simp [affineZero]

/-- In every row, site value `z` lands at `z-d*i`. -/
def affineList (i z : Fin q) : targetList (q * q) :=
  univ.image fun d : Fin q => finProdFinEquiv
    (d, (affineCoordinate q).symm
      (affineCoordinate q z - affineCoordinate q d * affineCoordinate q i))

@[simp] theorem affine_list_mem (i z d x : Fin q) :
    finProdFinEquiv (d, x) ∈ affineList q i z ↔
      affineCoordinate q x = affineCoordinate q z -
        affineCoordinate q d * affineCoordinate q i := by
  simp only [affineList, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d', he⟩
    have hp := finProdFinEquiv.injective he
    have hd : d' = d := congrArg Prod.fst hp
    subst d'
    have hx := congrArg Prod.snd hp
    have := congrArg (affineCoordinate q) hx
    simpa only [Equiv.apply_symm_apply] using this.symm
  · intro hx
    refine ⟨d, ?_⟩
    apply congrArg finProdFinEquiv
    apply Prod.ext
    · rfl
    · apply (affineCoordinate q).injective
      simpa only [Equiv.apply_symm_apply] using hx.symm

@[simp] theorem affine_list_card (i z : Fin q) : (affineList q i z).card = q := by
  unfold affineList
  rw [Finset.card_image_of_injective]
  · exact Fintype.card_fin q
  · intro d d' h
    exact congrArg Prod.fst (finProdFinEquiv.injective h)

theorem affine_list_disjoint (i : Fin q) {z w : Fin q} (hzw : z ≠ w) :
    Disjoint (affineList q i z) (affineList q i w) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨⟨d, x⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [affine_list_mem] at ha hb
  apply hzw
  apply (affineCoordinate q).injective
  exact sub_left_inj.mp (ha.symm.trans hb)

@[simp] theorem affine_list_zero_row (i z a : Fin q) :
    finProdFinEquiv (affineZero q, a) ∈ affineList q i z ↔ a = z := by
  rw [affine_list_mem]
  simp only [affine_coordinate_zero, zero_mul, sub_zero, Equiv.apply_eq_iff_eq]

theorem affine_list_injective (i : Fin q) : Function.Injective (affineList q i) := by
  intro z w h
  have hz : finProdFinEquiv (affineZero q, z) ∈ affineList q i z := by simp
  rw [h, affine_list_zero_row] at hz
  exact hz

/-- The common hit of two distinct sites, obtained from their hypothetical values. -/
def affineIntersection (i j z w : Fin q) : Fin (q * q) :=
  let d := (affineCoordinate q).symm
    ((affineCoordinate q z - affineCoordinate q w) /
      (affineCoordinate q i - affineCoordinate q j))
  finProdFinEquiv (d, (affineCoordinate q).symm
    (affineCoordinate q z - affineCoordinate q d * affineCoordinate q i))

theorem affine_list_inter (i j : Fin q) (hij : i ≠ j) (z w : Fin q) :
    affineList q i z ∩ affineList q j w = {affineIntersection q i j z w} := by
  have ht : affineCoordinate q i - affineCoordinate q j ≠ 0 :=
    sub_ne_zero.mpr (fun h => hij ((affineCoordinate q).injective h))
  ext a
  obtain ⟨⟨d, x⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [Finset.mem_inter, affine_list_mem, affine_list_mem, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hy⟩
    have hd : affineCoordinate q d =
        (affineCoordinate q z - affineCoordinate q w) /
          (affineCoordinate q i - affineCoordinate q j) := by
      apply (eq_div_iff ht).mpr
      calc
        _ = (affineCoordinate q z - (affineCoordinate q z -
            affineCoordinate q d * affineCoordinate q i)) -
            (affineCoordinate q w - (affineCoordinate q w -
              affineCoordinate q d * affineCoordinate q j)) := by ring
        _ = (affineCoordinate q z - affineCoordinate q x) -
            (affineCoordinate q w - affineCoordinate q x) := by rw [← hx, ← hy]
        _ = _ := by ring
    unfold affineIntersection
    apply congrArg finProdFinEquiv
    apply Prod.ext
    · apply (affineCoordinate q).injective
      simpa only [Equiv.apply_symm_apply] using hd
    · apply (affineCoordinate q).injective
      simpa only [Equiv.apply_symm_apply, ← hd] using hx
  · intro h
    have hp := finProdFinEquiv.injective h
    have hd : affineCoordinate q d =
        (affineCoordinate q z - affineCoordinate q w) /
          (affineCoordinate q i - affineCoordinate q j) := by
      have := congrArg (fun p => affineCoordinate q p.1) hp
      simpa only [affineIntersection, Equiv.apply_symm_apply] using this
    have hx : affineCoordinate q x = affineCoordinate q z -
        affineCoordinate q d * affineCoordinate q i := by
      have := congrArg (fun p => affineCoordinate q p.2) hp
      simpa only [affineIntersection, Equiv.apply_symm_apply, ← hd] using this
    refine ⟨hx, ?_⟩
    rw [hx, hd]
    field_simp
    <;> ring

@[simp] theorem affine_list_inter_card (i j : Fin q) (hij : i ≠ j) (z w : Fin q) :
    (affineList q i z ∩ affineList q j w).card = 1 := by
  rw [affine_list_inter q i j hij z w]
  exact Finset.card_singleton _

/-- The target-list path for arbitrary raw values. -/
def affinePath (v : Fin q → Fin q) : path (q*q) q := fun i => affineList q i (v i)

/-- Each ordered pair of distinct sites contributes exactly one common hit. -/
theorem affine_hit_product_sum (v : Fin q → Fin q) (i j : Fin q) (hij : i ≠ j) :
    (∑ a, hits (affinePath q v) i a * hits (affinePath q v) j a) = 1 := by
  calc
    _ = ∑ a : Fin (q*q), if a ∈ affineList q i (v i) ∩ affineList q j (v j)
        then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases hi : a ∈ affineList q i (v i)
      · by_cases hj : a ∈ affineList q j (v j) <;> simp [hits, affinePath, hi, hj]
      · simp [hits, affinePath, hi]
    _ = ((affineList q i (v i) ∩ affineList q j (v j)).card : ℝ) := by
      have he : (univ.filter fun a : Fin (q*q) =>
          a ∈ affineList q i (v i) ∩ affineList q j (v j)) =
          affineList q i (v i) ∩ affineList q j (v j) := by ext a; simp
      rw [← Finset.sum_filter, he]
      simp
    _ = 1 := by rw [affine_list_inter_card q i j hij]; norm_num

/-- The pair count is the same for every value path; no probabilistic
assumption is needed for this part of either counterexample. -/
theorem affine_pair_count (v : Fin q → Fin q) :
    (∑ a, N (affinePath q v) a * (N (affinePath q v) a - 1)) =
      (q : ℝ) * ((q : ℝ) - 1) := by
  simp_rw [← pair_count_eq_factorial]
  unfold pairCount
  calc
    _ = ∑ i : Fin q, ∑ j : Fin q, ∑ a : Fin (q*q),
        if i ≠ j then hits (affinePath q v) i a * hits (affinePath q v) j a
        else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i : Fin q, ∑ j : Fin q, if i ≠ j then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ne_eq, not_false_eq_true, if_true]
        exact affine_hit_product_sum q v i j hij
    _ = ∑ i : Fin q, ((q : ℝ) - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ j : Fin q, ((1 : ℝ) - if i = j then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hij : i = j <;> simp [hij]
        _ = _ := by simp [Finset.sum_sub_distrib]
    _ = _ := by simp; ring

/-- In the zero row, a bijective site sequence deterministically gives single occupancy. -/
theorem affine_zero_row_hit_count (v : Fin q → Fin q) (hv : Function.Bijective v)
    (a : Fin q) : N (affinePath q v) (finProdFinEquiv (affineZero q, a)) = 1 := by
  simp only [N, hits, affinePath, affine_list_zero_row]
  calc
    _ = ∑ z : Fin q, if a = z then (1 : ℝ) else 0 :=
      hv.sum_comp (fun z : Fin q => if a = z then (1 : ℝ) else 0)
    _ = 1 := by simp

/-- An affine map with nonzero slope is a permutation. -/
def affineLinearEquiv (a b : ZMod q) (ha : a ≠ 0) : Fin q ≃ Fin q where
  toFun i := (affineCoordinate q).symm (a * affineCoordinate q i + b)
  invFun z := (affineCoordinate q).symm ((affineCoordinate q z - b) / a)
  left_inv i := by
    apply (affineCoordinate q).injective
    simp only [Equiv.apply_symm_apply]
    field_simp
    <;> ring
  right_inv z := by
    apply (affineCoordinate q).injective
    simp only [Equiv.apply_symm_apply]
    field_simp
    <;> ring

#print axioms affine_list_inter_card
#print axioms affine_pair_count
#print axioms affine_zero_row_hit_count

end LambertDigits.Probability
