import LambertDigits.Probability.AffineGeometry
import LambertDigits.Probability.UniformDistribution

/-!
# The uniform affine source and its actual prefix fibers

The source consists of two independent uniform coefficients.
Two distinct evaluations determine them exactly. Every conditional
probability is computed from the actual image law.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
variable (q : ℕ) [Fact q.Prime]

/-- The affine value path, before its encoding as target lists. -/
def affineValues (ab : Fin q × Fin q) (i : Fin q) : Fin q :=
  (affineCoordinate q).symm
    (affineCoordinate q ab.1 * affineCoordinate q i + affineCoordinate q ab.2)

@[simp] theorem affine_values_coordinate (ab : Fin q × Fin q) (i : Fin q) :
    affineCoordinate q (affineValues q ab i) =
      affineCoordinate q ab.1 * affineCoordinate q i + affineCoordinate q ab.2 := by
  simp [affineValues]

/-- A single evaluation bijectively replaces the intercept. -/
def affineEvaluation (i : Fin q) : (Fin q × Fin q) ≃ (Fin q × Fin q) where
  toFun ab := (ab.1, affineValues q ab i)
  invFun az := (az.1, (affineCoordinate q).symm
    (affineCoordinate q az.2 - affineCoordinate q az.1 * affineCoordinate q i))
  left_inv ab := by
    apply Prod.ext
    · rfl
    · apply (affineCoordinate q).injective
      simp only [Equiv.apply_symm_apply, affine_values_coordinate]
      ring
  right_inv az := by
    apply Prod.ext
    · rfl
    · apply (affineCoordinate q).injective
      simp only [affine_values_coordinate, Equiv.apply_symm_apply]
      ring

/-- Two distinct evaluations parametrize the entire coefficient source. -/
def affineTwoEvaluations (i j : Fin q) (hij : i ≠ j) :
    (Fin q × Fin q) ≃ (Fin q × Fin q) where
  toFun ab := (affineValues q ab i, affineValues q ab j)
  invFun yz :=
    let a := (affineCoordinate q).symm
      ((affineCoordinate q yz.2 - affineCoordinate q yz.1) /
        (affineCoordinate q j - affineCoordinate q i))
    (a, (affineCoordinate q).symm
      (affineCoordinate q yz.1 - affineCoordinate q a * affineCoordinate q i))
  left_inv ab := by
    have hden : affineCoordinate q j - affineCoordinate q i ≠ 0 :=
      sub_ne_zero.mpr (fun h => hij ((affineCoordinate q).injective h.symm))
    apply Prod.ext <;> apply (affineCoordinate q).injective
    · simp only [Equiv.apply_symm_apply, affine_values_coordinate]
      field_simp
      <;> ring
    · simp only [Equiv.apply_symm_apply, affine_values_coordinate]
      field_simp
      <;> ring
  right_inv yz := by
    have hden : affineCoordinate q j - affineCoordinate q i ≠ 0 :=
      sub_ne_zero.mpr (fun h => hij ((affineCoordinate q).injective h.symm))
    apply Prod.ext <;> apply (affineCoordinate q).injective
    · simp only [affine_values_coordinate, Equiv.apply_symm_apply]
      ring
    · simp only [affine_values_coordinate, Equiv.apply_symm_apply]
      field_simp
      <;> ring

/-- The first two sites in the explicitly fixed reading order. -/
def affineFirst : Fin q := ⟨0, (Fact.out : q.Prime).pos⟩
def affineSecond : Fin q := ⟨1, (Fact.out : q.Prime).one_lt⟩

@[simp] theorem affine_first_val : (affineFirst q).val = 0 := rfl
@[simp] theorem affine_second_val : (affineSecond q).val = 1 := rfl

theorem affine_first_ne_second : affineFirst q ≠ affineSecond q := by
  intro h
  have := congrArg Fin.val h
  norm_num [affineFirst, affineSecond] at this

/-- Two prefix values already determine the source; subsequent values are not random. -/
theorem affine_prefix_determined (n : ℕ) (hn : 2 ≤ n) (ab cd : Fin q × Fin q) :
    equalTo n (affineValues q ab) (affineValues q cd) ↔ ab = cd := by
  constructor
  · intro h
    apply (affineTwoEvaluations q (affineFirst q) (affineSecond q)
      (affine_first_ne_second q)).injective
    apply Prod.ext
    · exact h (affineFirst q) (by simp; omega)
    · exact h (affineSecond q) (by simp; omega)
  · rintro rfl
    exact equalTo.refl _ _

theorem affine_values_injective : Function.Injective (affineValues q) := by
  intro ab cd h
  apply (affine_prefix_determined q 2 le_rfl ab cd).mp
  intro i _
  exact congrFun h i

/-- The actual path law of the affine example. -/
def affineLaw : Law (Fin q → Fin q) :=
  imageLaw (equalLaw (Fin q × Fin q)) (affineValues q)

/-- The full uniform product reference on site values. -/
def affineReference (_i z : Fin q) : ℝ := (equalLaw (Fin q)).mass z

@[simp] theorem affine_reference_eq (i z : Fin q) : affineReference q i z = 1 / (q : ℝ) := by
  simp [affineReference]

theorem affine_law_mass_at_path (ab : Fin q × Fin q) :
    (affineLaw q).mass (affineValues q ab) = 1 / ((q : ℝ) * q) := by
  change imageWeight (equalLaw (Fin q × Fin q)).mass (affineValues q)
    (affineValues q ab) = _
  rw [image_weight_injective_atom _ _ (affine_values_injective q)]
  simp

theorem affine_law_mass_pos (ab : Fin q × Fin q) :
    0 < (affineLaw q).mass (affineValues q ab) := by
  rw [affine_law_mass_at_path]
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  positivity

/-- Every individual site value is uniform, by an actual source bijection. -/
theorem affine_sum_single (i : Fin q) (f : Fin q → ℝ) :
    (∑ ab : Fin q × Fin q, f (affineValues q ab i)) =
      (q : ℝ) * ∑ z : Fin q, f z := by
  have he := (affineEvaluation q i).sum_comp (fun az : Fin q × Fin q => f az.2)
  simpa only [affineEvaluation, Equiv.coe_fn_mk, Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using he

/-- A prefix of length one is exactly knowledge of the first value. -/
theorem affine_prefix_one (x y : Fin q → Fin q) :
    equalTo 1 x y ↔ x (affineFirst q) = y (affineFirst q) := by
  constructor
  · intro h
    exact h (affineFirst q) (by simp)
  · intro h i hi
    have he : i = affineFirst q := by apply Fin.ext; simp only [affine_first_val]; omega
    simpa only [he] using h

/-- After the first value, the second remains uniform; the count is
performed within its actual prefix fiber. -/
theorem affine_sum_second (ab : Fin q × Fin q) (i : Fin q) (hi : i.val = 1)
    (f : Fin q → ℝ) :
    (∑ cd : Fin q × Fin q,
      if equalTo i.val (affineValues q ab) (affineValues q cd)
      then f (affineValues q cd i) else 0) = ∑ z : Fin q, f z := by
  have hne : affineFirst q ≠ i := by
    intro h
    have := congrArg Fin.val h
    simp only [affine_first_val, hi] at this
    contradiction
  calc
    _ = ∑ yz : Fin q × Fin q,
        if affineValues q ab (affineFirst q) = yz.1 then f yz.2 else 0 := by
      apply Fintype.sum_equiv (affineTwoEvaluations q (affineFirst q) i hne)
      intro cd
      simp only [hi, affine_prefix_one, affineTwoEvaluations, Equiv.coe_fn_mk]
      split_ifs with h <;> simp [h]
    _ = _ := by rw [Fintype.sum_prod_type]; simp

/-- The actual conditional expectation: two uniform steps, then a point mass.
The fixed reference plays no role in this computation. -/
theorem affine_conditional_function (i : Fin q) (ab : Fin q × Fin q) (f : Fin q → ℝ) :
    conditionalExpectation (affineLaw q).mass i.val (fun x => f (x i))
      (affineValues q ab) =
      if i.val < 2 then (∑ z : Fin q, f z) / (q : ℝ)
      else f (affineValues q ab i) := by
  change conditionalExpectation
    (imageWeight (equalLaw (Fin q × Fin q)).mass (affineValues q))
      i.val (fun x => f (x i)) (affineValues q ab) = _
  rw [conditional_expectation_equal_image]
  by_cases h0 : i.val = 0
  · have hf : (univ.filter fun cd : Fin q × Fin q =>
        equalTo i.val (affineValues q ab) (affineValues q cd)) = univ := by
      ext cd
      simp [h0]
    rw [hf]
    simp only [h0, Nat.zero_lt_succ, if_true, equal_to_zero,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [affine_sum_single]
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
    field_simp
  · by_cases h1 : i.val = 1
    · have hn := affine_sum_second q ab i h1 f
      have hd : ((univ.filter fun cd : Fin q × Fin q =>
          equalTo i.val (affineValues q ab) (affineValues q cd)).card : ℝ) = q := by
        have he := affine_sum_second q ab i h1 (fun _ => 1)
        simpa only [Finset.sum_boole, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one] using he
      rw [hn, hd, if_pos (by omega)]
    · have hi : 2 ≤ i.val := by omega
      have hf : (univ.filter fun cd : Fin q × Fin q =>
          equalTo i.val (affineValues q ab) (affineValues q cd)) = {ab} := by
        ext cd
        simp [affine_prefix_determined q i.val hi, eq_comm]
      rw [hf]
      simp only [affine_prefix_determined q i.val hi, if_neg (by omega : ¬ i.val < 2)]
      simp [eq_comm]

/-- The exact budget against the independent uniform site reference. -/
theorem affine_kl :
    kl (affineLaw q).mass (fun x => ∏ i, affineReference q i (x i)) =
      ((q : ℝ) - 2) * Real.log q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hlog : Real.log ((1 / ((q : ℝ) * q)) / (1 / (q : ℝ)) ^ q) =
      ((q : ℝ) - 2) * Real.log q := by
    rw [Real.log_div (one_div_ne_zero (mul_ne_zero hq.ne' hq.ne'))
      (pow_ne_zero _ (one_div_ne_zero hq.ne')),
      Real.log_pow, Real.log_div one_ne_zero (mul_ne_zero hq.ne' hq.ne'),
      Real.log_mul hq.ne' hq.ne', Real.log_div one_ne_zero hq.ne']
    simp only [Real.log_one]
    ring
  change expectation (imageWeight (equalLaw (Fin q × Fin q)).mass (affineValues q))
    (fun x => Real.log ((affineLaw q).mass x / (∏ i, affineReference q i (x i)))) = _
  rw [image_weight_expectation]
  simp only [affine_law_mass_at_path, affine_reference_eq, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hlog]
  exact expectation_constant (equalLaw (Fin q × Fin q)) _

#print axioms affine_conditional_function
#print axioms affine_kl

end LambertDigits.Probability
