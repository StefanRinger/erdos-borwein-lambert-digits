import LambertDigits.Probability.AffineSource
import LambertDigits.Probability.AffineField

/-! # The affine counterexample from Remark

An actual reading field with exactly computed original entropy,
actual conditional square sum, pair count and void fraction.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
variable (q : ℕ) [Fact q.Prime]

/-- The affine counterexample in exactly the required data structure. -/
def affineCountermodel : ReadField Unit (q*q) q := affineField q (affineLaw q)

theorem affine_countermodel_geometry :
    Geometry (affineCountermodel q) (q*q) 1 q (fun _ _ => q) :=
  affine_field_geometry q (affineLaw q)

theorem affine_countermodel_kbar :
    (affineCountermodel q).Kbar = ((q : ℝ) - 2) * Real.log q := by
  rw [affineCountermodel, affine_field_kbar]
  simpa only [affine_reference_eq] using affine_kl q

theorem affine_countermodel_p2 :
    (affineCountermodel q).P2 = (q : ℝ) * ((q : ℝ) - 1) :=
  affine_field_p2 q (affineLaw q)

theorem affine_countermodel_b : (affineCountermodel q).b = 1 :=
  affine_field_b q (affineLaw q)

/-- The individual site values are actually uniform, without asserting independence. -/
theorem affine_law_marginal (i z : Fin q) :
    expectation (affineLaw q).mass (fun x => if x i = z then 1 else 0) =
      1 / (q : ℝ) := by
  change expectation (imageWeight (equalLaw (Fin q × Fin q)).mass (affineValues q))
    (fun x => if x i = z then 1 else 0) = _
  rw [image_weight_expectation, expectation_equal_law,
    affine_sum_single q i (fun w => if w = z then 1 else 0)]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  simp [Fintype.card_prod, hq]

theorem affine_countermodel_mean_one (a : Fin (q*q)) :
    expectation ((affineCountermodel q).P ()) (fun y => N y a) = 1 :=
  affine_field_mean_one q (affineLaw q) (affine_law_marginal q) a

theorem affine_countermodel_reference_hits (i : Fin q) (a : Fin (q*q)) :
    (affineCountermodel q).referenceHits () i a = 1 / (q : ℝ) :=
  affine_field_reference_hits q (affineLaw q) i a

/-- The conditional hit squares are computed before any averaging. -/
theorem affine_conditional_square_sum (i : Fin q) (ab : Fin q × Fin q) :
    (∑ a : Fin (q*q),
      (conditionalExpectation (affineLaw q).mass i.val
        (fun y => if a ∈ affineList q i (y i) then 1 else 0) (affineValues q ab)) ^ 2) =
      if i.val < 2 then 1 else (q : ℝ) := by
  have hce (a : Fin (q*q)) := affine_conditional_function q i ab
    (fun z => if a ∈ affineList q i z then (1 : ℝ) else 0)
  simp_rw [hce]
  by_cases hi : i.val < 2
  · simp only [hi, if_true, affine_list_mem_iff_value]
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
    simp [hq]
    field_simp
  · simp only [hi, if_false]
    simp only [ite_pow, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    calc
      _ = ∑ a, hits (affinePath q (affineValues q ab)) i a := by
        apply Finset.sum_congr rfl
        intro a _
        unfold hits affinePath
        split_ifs with h <;> simp [h]
      _ = q := by rw [sum_hits_cells]; simp [affinePath]

/-- The first two summands are one; each subsequent summand is q. -/
theorem affine_sum_early :
    (∑ i : Fin q, if i.val < 2 then (1 : ℝ) else (q : ℝ)) =
      2 + (q : ℝ) * ((q : ℝ) - 2) := by
  have hf : (univ.filter fun i : Fin q => i.val < 2) =
      {affineFirst q, affineSecond q} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, affine_first_val, affine_second_val]
    omega
  have hc : (∑ i : Fin q, if i.val < 2 then (1 : ℝ) else 0) = 2 := by
    rw [Finset.sum_boole, hf, Finset.card_pair (affine_first_ne_second q)]
    norm_num
  calc
    _ = ∑ i : Fin q, ((q : ℝ) - ((q : ℝ) - 1) *
        (if i.val < 2 then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    _ = (q : ℝ) * q - ((q : ℝ) - 1) * 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
      simp
    _ = _ := by ring

/-- The raw conditional square sum, before the information-free list encoding. -/
theorem affine_raw_s2 :
    rawS2 (affineLaw q).mass (affineList q) =
      2 + (q : ℝ) * ((q : ℝ) - 2) := by
  unfold rawS2
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin q, expectation (affineLaw q).mass (fun x =>
        ∑ a : Fin (q*q), (conditionalExpectation (affineLaw q).mass i.val
          (fun y => if a ∈ affineList q i (y i) then 1 else 0) x) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (expectation_sum _ _).symm
    _ = ∑ i : Fin q, if i.val < 2 then (1 : ℝ) else (q : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      change expectation (imageWeight (equalLaw (Fin q × Fin q)).mass (affineValues q)) _ = _
      rw [image_weight_expectation]
      simp only [affine_conditional_square_sum]
      exact expectation_constant (equalLaw (Fin q × Fin q)) _
    _ = _ := affine_sum_early q

/-- The exact actual square sum of the required reading field. -/
theorem affine_countermodel_s2 :
    (affineCountermodel q).S2 = 2 + (q : ℝ) * ((q : ℝ) - 2) := by
  rw [affineCountermodel, affine_field_s2, affine_raw_s2]

/-- The complete pathwise hit-count formula: one concentrated row,
with all other rows singly occupied. -/
theorem affine_n_formula (ab : Fin q × Fin q) (d x : Fin q) :
    N (affinePath q (affineValues q ab)) (finProdFinEquiv (d, x)) =
      if d = ab.1 then (if x = ab.2 then (q : ℝ) else 0) else 1 := by
  by_cases hd : d = ab.1
  · subst d
    have hm (i : Fin q) : finProdFinEquiv (ab.1, x) ∈ affineList q i (affineValues q ab i) ↔
        x = ab.2 := by
      rw [affine_list_mem, affine_values_coordinate]
      have he : affineCoordinate q ab.1 * affineCoordinate q i + affineCoordinate q ab.2 -
          affineCoordinate q ab.1 * affineCoordinate q i = affineCoordinate q ab.2 := by ring
      rw [he]
      exact (affineCoordinate q).injective.eq_iff
    simp only [N, hits, affinePath, hm, if_true]
    by_cases hx : x = ab.2 <;> simp [hx]
  · have hs : affineCoordinate q ab.1 - affineCoordinate q d ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      exact hd ((affineCoordinate q).injective he).symm
    let E := affineLinearEquiv q
      (affineCoordinate q ab.1 - affineCoordinate q d) (affineCoordinate q ab.2) hs
    have hm (i : Fin q) : finProdFinEquiv (d, x) ∈ affineList q i (affineValues q ab i) ↔
        x = E i := by
      rw [affine_list_mem, affine_values_coordinate]
      have he : affineCoordinate q (E i) =
          affineCoordinate q ab.1 * affineCoordinate q i + affineCoordinate q ab.2 -
            affineCoordinate q d * affineCoordinate q i := by
        dsimp [E, affineLinearEquiv]
        rw [Equiv.apply_symm_apply]
        ring
      rw [← he]
      exact (affineCoordinate q).injective.eq_iff
    simp only [N, hits, affinePath, hm, if_neg hd]
    calc
      _ = ∑ z : Fin q, if x = z then (1 : ℝ) else 0 :=
        E.sum_comp (fun z => if x = z then (1 : ℝ) else 0)
      _ = 1 := by simp

/-- On every actual path, exactly q−1 cells are empty. -/
theorem affine_empty_cells (ab : Fin q × Fin q) :
    (∑ a : Fin (q*q), if N (affinePath q (affineValues q ab)) a = 0
      then (1 : ℝ) else 0) = (q : ℝ) - 1 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hm (d x : Fin q) :
      (if N (affinePath q (affineValues q ab)) (finProdFinEquiv (d, x)) = 0
        then (1 : ℝ) else 0) =
      if d = ab.1 then (if x = ab.2 then 0 else 1) else 0 := by
    rw [affine_n_formula]
    by_cases hd : d = ab.1
    · by_cases hx : x = ab.2 <;> simp [hd, hx, hq]
    · simp [hd]
  have hxsum : (∑ x : Fin q, if x = ab.2 then (0 : ℝ) else 1) = (q : ℝ) - 1 := by
    calc
      _ = ∑ x : Fin q, ((1 : ℝ) - if x = ab.2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> norm_num
      _ = _ := by simp [Finset.sum_sub_distrib]
  rw [← (finProdFinEquiv : Fin q × Fin q ≃ Fin (q*q)).sum_comp
    (fun a => if N (affinePath q (affineValues q ab)) a = 0 then (1 : ℝ) else 0)]
  rw [Fintype.sum_prod_type]
  simp_rw [hm]
  simp [hxsum]

/-- The exact void fraction tends to zero although all remaining entropy,
co-degree and pair assumptions of the proposed extension hold. -/
theorem affine_countermodel_empty :
    (affineCountermodel q).empty = ((q : ℝ) - 1) / ((q : ℝ) * q) := by
  change (affineField q (affineLaw q)).empty = _
  simp only [ReadField.empty, Finset.univ_unique, Finset.sum_singleton]
  rw [show (affineField q (affineLaw q)).π () = 1 from rfl, one_mul,
    ← expectation_sum]
  rw [affine_field_counter_test q (affineLaw q)
    (fun v => ∑ a, if v a = 0 then (1 : ℝ) else 0)]
  change expectation (imageWeight (equalLaw (Fin q × Fin q)).mass (affineValues q))
    (fun x => ∑ a, if N (affinePath q x) a = 0 then (1 : ℝ) else 0) /
      ((q*q : ℕ) : ℝ) = _
  rw [image_weight_expectation]
  simp only [affine_empty_cells, expectation_constant, Nat.cast_mul]

#print axioms affine_n_formula
#print axioms affine_countermodel_empty

#print axioms affine_countermodel_kbar
#print axioms affine_countermodel_s2
#print axioms affine_countermodel_p2

end LambertDigits.Probability
