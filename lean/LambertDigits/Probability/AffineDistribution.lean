import LambertDigits.Probability.AffineBounds

/-!
# The exact hit-count distribution of the affine counterexample

The result holds for every individual cell fixed in advance.
In particular, concentration at exactly one hit is stronger than
the statement for an additionally uniform random cell.
-/
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset
namespace LambertDigits.Probability
variable (q : ℕ) [Fact q.Prime]

private theorem affine_sum_exception (a : Fin q) (u v : ℝ) :
    (∑ z : Fin q, if a = z then u else v) = u + ((q : ℝ) - 1) * v := by
  calc
    _ = ∑ z : Fin q, (v + if a = z then u - v else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> ring
    _ = (q : ℝ) * v + (u - v) := by simp [Finset.sum_add_distrib]
    _ = _ := by ring

/-- The complete finite hit-count law, characterized by arbitrary real tests.
No asymptotic or integrability assumption is needed. -/
theorem affine_countermodel_counter_law (a : Fin (q*q)) (f : ℝ → ℝ) :
    expectation ((affineCountermodel q).P ()) (fun y => f (N y a)) =
      (((q : ℝ) - 1) / ((q : ℝ) * q)) * f 0 +
      (((q : ℝ) - 1) / q) * f 1 +
      (1 / ((q : ℝ) * q)) * f q := by
  change expectation ((affineField q (affineLaw q)).P ()) (fun y => f (N y a)) = _
  rw [affine_field_counter_test q (affineLaw q) (fun v => f (v a))]
  change expectation (imageWeight (equalLaw (Fin q × Fin q)).mass (affineValues q))
    (fun v => f (N (affinePath q v) a)) = _
  rw [image_weight_expectation, expectation_equal_law]
  obtain ⟨⟨d, x⟩, rfl⟩ := finProdFinEquiv.surjective a
  have hs : (∑ ab : Fin q × Fin q,
      f (N (affinePath q (affineValues q ab)) (finProdFinEquiv (d, x)))) =
      f q + ((q : ℝ) - 1) * f 0 + ((q : ℝ) - 1) * q * f 1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ A : Fin q, if d = A then (f q + ((q : ℝ) - 1) * f 0)
          else (q : ℝ) * f 1 := by
        apply Finset.sum_congr rfl
        intro A _
        by_cases hd : d = A
        · simp only [affine_n_formula, hd, if_true, apply_ite]
          exact affine_sum_exception q x (f q) (f 0)
        · simp [affine_n_formula, hd]
      _ = _ := by rw [affine_sum_exception]; ring
  rw [hs]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  field_simp
  <;> ring

/-- The exact void probability of each individual cell. -/
theorem affine_countermodel_zero_mass (a : Fin (q*q)) :
    expectation ((affineCountermodel q).P ()) (fun y => if N y a = 0 then 1 else 0) =
      ((q : ℝ) - 1) / ((q : ℝ) * q) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  simpa [hq] using affine_countermodel_counter_law q a
    (fun z => if z = 0 then (1 : ℝ) else 0)

/-- The mass at exactly one hit. -/
theorem affine_countermodel_unit_mass (a : Fin (q*q)) :
    expectation ((affineCountermodel q).P ()) (fun y => if N y a = 1 then 1 else 0) =
      ((q : ℝ) - 1) / q := by
  have hq : (q : ℝ) ≠ 1 := ne_of_gt (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  simpa [hq] using affine_countermodel_counter_law q a
    (fun z => if z = 1 then (1 : ℝ) else 0)

/-- The mass at q hits. -/
theorem affine_countermodel_q_mass (a : Fin (q*q)) :
    expectation ((affineCountermodel q).P ()) (fun y => if N y a = (q : ℝ) then 1 else 0) =
      1 / ((q : ℝ) * q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hq1 : (q : ℝ) ≠ 1 := ne_of_gt (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  simpa [hq0.symm, hq1.symm] using affine_countermodel_counter_law q a
    (fun z => if z = (q : ℝ) then (1 : ℝ) else 0)

/-- The probability of deviating from one is exactly 1/q. -/
theorem affine_countermodel_non_one (a : Fin (q*q)) :
    expectation ((affineCountermodel q).P ()) (fun y => if N y a ≠ 1 then 1 else 0) =
      1 / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hq1 : (q : ℝ) ≠ 1 := ne_of_gt (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  rw [affine_countermodel_counter_law q a (fun z => if z ≠ 1 then (1 : ℝ) else 0)]
  simp only [ne_eq, zero_ne_one, not_false_eq_true, if_true, mul_one,
    not_true_eq_false, if_false, mul_zero, add_zero, hq1]
  field_simp
  <;> ring

/-- For every cell sequence chosen in advance, the hit counts concentrate
at one; the error is uniform over all cells. -/
theorem affine_prime_array_concentration_one (a : ∀ n, Fin (affinePrimeCells n)) :
    Tendsto (fun n => expectation ((affinePrimeArray n).P ())
      (fun y => if N y (a n) ≠ 1 then 1 else 0)) atTop (𝓝 0) := by
  simpa only [affinePrimeArray, affine_countermodel_non_one] using countermodel_prime_inv_zero

#print axioms affine_countermodel_counter_law
#print axioms affine_prime_array_concentration_one

end LambertDigits.Probability
