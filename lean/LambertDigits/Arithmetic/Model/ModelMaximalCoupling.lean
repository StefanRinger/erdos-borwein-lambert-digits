import LambertDigits.Arithmetic.Model.ModelTotalVariation

/-!
# Explicit maximal coupling of discrete probability masses

Mass min(pₐ,qₐ) is coupled on the diagonal;
the two residual masses are coupled independently with each other.
Their common total mass is the total variation δ. The case δ=0
is separated explicitly: every residual mass then vanishes.

This constructs arbitrary discrete distributions before target list
projection. It does not establish a reading field core contract.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.DiscreteDistribution

set_option backward.isDefEq.respectTransparency false

variable {A : Type}

theorem totalvariation_symm (p q : DiscreteDistribution A) :
    p.totalvariation q = q.totalvariation p := by
  unfold totalvariation
  congr 1
  exact tsum_congr (fun a => abs_sub_comm _ _)

/-- The common atomic mass that can be coupled on the diagonal. -/
def jointMass (p q : DiscreteDistribution A) (a : A) : ℝ :=
  min (p.mass a) (q.mass a)

/-- The left remainder after subtracting the common atomic mass. -/
def remainderMass (p q : DiscreteDistribution A) (a : A) : ℝ :=
  p.mass a - jointMass p q a

theorem joint_mass_nonneg (p q : DiscreteDistribution A) (a : A) :
    0 ≤ jointMass p q a := le_min (p.nonneg a) (q.nonneg a)

theorem remainder_mass_nonneg (p q : DiscreteDistribution A) (a : A) :
    0 ≤ remainderMass p q a := sub_nonneg.mpr (min_le_left _ _)

theorem remainder_mass_le_mass (p q : DiscreteDistribution A) (a : A) :
    remainderMass p q a ≤ p.mass a := by
  unfold remainderMass
  exact sub_le_self _ (joint_mass_nonneg p q a)

theorem remainder_mass_summable (p q : DiscreteDistribution A) : Summable (remainderMass p q) :=
  Summable.of_nonneg_of_le (remainder_mass_nonneg p q) (remainder_mass_le_mass p q)
    p.sum.summable

theorem remainder_mass_eq_negative_difference (p q : DiscreteDistribution A) (a : A) :
    remainderMass p q a = negativeDifference q p a := by
  unfold remainderMass jointMass negativeDifference
  by_cases h : q.mass a ≤ p.mass a
  · rw [if_pos h, min_eq_right h]
  · rw [if_neg h, min_eq_left (le_of_not_ge h), sub_self]

/-- Both residual masses have exactly the mass of the total variation. -/
theorem remainder_mass_tsum (p q : DiscreteDistribution A) :
    (∑' a, remainderMass p q a) = p.totalvariation q := by
  simp_rw [remainder_mass_eq_negative_difference]
  exact (total_variation_eq_negative_sum q p).symm.trans (totalvariation_symm q p)

theorem remainder_mass_zero_of_total_variation_zero (p q : DiscreteDistribution A)
    (hδ : p.totalvariation q = 0) (a : A) : remainderMass p q a = 0 := by
  have hle := (remainder_mass_summable p q).le_tsum a
    (fun b _ => remainder_mass_nonneg p q b)
  rw [remainder_mass_tsum, hδ] at hle
  exact le_antisymm hle (remainder_mass_nonneg p q a)

theorem joint_mass_eq_mass_of_total_variation_zero
    (p q : DiscreteDistribution A) (hδ : p.totalvariation q = 0) (a : A) :
    jointMass p q a = p.mass a := by
  have h := remainder_mass_zero_of_total_variation_zero p q hδ a
  unfold remainderMass at h
  linarith

/-- The residual masses have disjoint supports. -/
theorem remainder_mass_mul_same_zero (p q : DiscreteDistribution A) (a : A) :
    remainderMass p q a * remainderMass q p a = 0 := by
  unfold remainderMass jointMass
  by_cases h : p.mass a ≤ q.mass a
  · simp [min_eq_left h, min_eq_right h]
  · have h' : q.mass a ≤ p.mass a := le_of_not_ge h
    simp [min_eq_left h', min_eq_right h']

/-- Cancellation is valid also at δ=0 because every residual atom then vanishes. -/
theorem remainder_mass_mul_tv_div (p q : DiscreteDistribution A) (a : A) :
    remainderMass p q a * p.totalvariation q / p.totalvariation q = remainderMass p q a := by
  by_cases hδ : p.totalvariation q = 0
  · rw [remainder_mass_zero_of_total_variation_zero p q hδ a]
    simp
  · exact mul_div_cancel_right₀ _ hδ

/-- Explicit mass of the maximal coupling, including its well-defined zero-TV case. -/
def maximalCouplingMass (p q : DiscreteDistribution A) (ab : A × A) : ℝ :=
  (if ab.1 = ab.2 then jointMass p q ab.1 else 0) +
    remainderMass p q ab.1 * remainderMass q p ab.2 / p.totalvariation q

theorem maximal_coupling_mass_nonneg (p q : DiscreteDistribution A) (ab : A × A) :
    0 ≤ maximalCouplingMass p q ab := by
  unfold maximalCouplingMass
  apply add_nonneg
  · split_ifs
    · exact joint_mass_nonneg p q ab.1
    · exact le_rfl
  · exact div_nonneg (mul_nonneg (remainder_mass_nonneg p q ab.1)
      (remainder_mass_nonneg q p ab.2)) (totalvariation_nonneg p q)

theorem maximal_coupling_mass_row_summable (p q : DiscreteDistribution A) (a : A) :
    Summable (fun b => maximalCouplingMass p q (a, b)) := by
  exact (hasSum_ite_eq' a (jointMass p q a)).summable.add
    (((remainder_mass_summable q p).mul_left (remainderMass p q a)).div_const _)

theorem maximal_coupling_mass_row (p q : DiscreteDistribution A) (a : A) :
    (∑' b, maximalCouplingMass p q (a, b)) = p.mass a := by
  unfold maximalCouplingMass
  rw [(hasSum_ite_eq' a (jointMass p q a)).summable.tsum_add
    (((remainder_mass_summable q p).mul_left (remainderMass p q a)).div_const _)]
  simp only [tsum_ite_eq', tsum_div_const, tsum_mul_left, remainder_mass_tsum]
  rw [totalvariation_symm q p, remainder_mass_mul_tv_div]
  unfold remainderMass
  ring

theorem maximal_coupling_mass_swap (p q : DiscreteDistribution A) (a b : A) :
    maximalCouplingMass p q (a, b) = maximalCouplingMass q p (b, a) := by
  unfold maximalCouplingMass
  rw [totalvariation_symm p q]
  by_cases h : a = b
  · subst b
    simp [jointMass, min_comm, mul_comm]
  · simp [h, Ne.symm h, mul_comm]

theorem maximal_coupling_mass_column (p q : DiscreteDistribution A) (b : A) :
    (∑' a, maximalCouplingMass p q (a, b)) = q.mass b := by
  simp_rw [maximal_coupling_mass_swap p q]
  exact maximal_coupling_mass_row q p b

theorem maximal_coupling_mass_summable (p q : DiscreteDistribution A) :
    Summable (maximalCouplingMass p q) := by
  apply (summable_prod_of_nonneg (maximal_coupling_mass_nonneg p q)).mpr
  refine ⟨maximal_coupling_mass_row_summable p q, ?_⟩
  simpa only [maximal_coupling_mass_row] using p.sum.summable

theorem maximal_coupling_mass_has_sum (p q : DiscreteDistribution A) :
    HasSum (maximalCouplingMass p q) 1 := by
  have hs := maximal_coupling_mass_summable p q
  have ht : (∑' ab, maximalCouplingMass p q ab) = 1 := by
    rw [hs.tsum_prod]
    simp_rw [maximal_coupling_mass_row]
    exact p.sum.tsum_eq
  simpa only [ht] using hs.hasSum

/-- The explicit maximal probability coupling on the original atom type. -/
def maximalCoupling (p q : DiscreteDistribution A) : DiscreteDistribution (A × A) where
  mass := maximalCouplingMass p q
  nonneg := maximal_coupling_mass_nonneg p q
  sum := maximal_coupling_mass_has_sum p q

/-- The construction's fully expanded atom formula. -/
theorem maximal_coupling_mass (p q : DiscreteDistribution A) (a b : A) :
    (maximalCoupling p q).mass (a, b) =
      (if a = b then min (p.mass a) (q.mass a) else 0) +
        (p.mass a - min (p.mass a) (q.mass a)) *
          (q.mass b - min (q.mass b) (p.mass b)) / p.totalvariation q := rfl

theorem maximal_coupling_left (p q : DiscreteDistribution A) :
    (maximalCoupling p q).image Prod.fst = p := by
  apply ext_mass
  intro a
  rw [image_fst_mass]
  exact maximal_coupling_mass_row p q a

theorem maximal_coupling_right (p q : DiscreteDistribution A) :
    (maximalCoupling p q).image Prod.snd = q := by
  apply ext_mass
  intro b
  rw [image_snd_mass]
  exact maximal_coupling_mass_column p q b

/-- At zero totalvariation the formula really is the diagonal law of p. -/
theorem maximal_coupling_mass_tv_zero (p q : DiscreteDistribution A)
    (hδ : p.totalvariation q = 0) (ab : A × A) :
    (maximalCoupling p q).mass ab = if ab.1 = ab.2 then p.mass ab.1 else 0 := by
  change maximalCouplingMass p q ab = _
  unfold maximalCouplingMass
  rw [remainder_mass_zero_of_total_variation_zero p q hδ ab.1,
    joint_mass_eq_mass_of_total_variation_zero p q hδ ab.1]
  simp

theorem maximal_coupling_mass_discrepancy (p q : DiscreteDistribution A) (ab : A × A) :
    (if ab.1 ≠ ab.2 then maximalCouplingMass p q ab else 0) =
      remainderMass p q ab.1 * remainderMass q p ab.2 / p.totalvariation q := by
  rcases ab with ⟨a, b⟩
  by_cases h : a = b
  · subst b
    simp only [ne_eq, not_true_eq_false, if_false, remainder_mass_mul_same_zero, zero_div]
  · simp [maximalCouplingMass, h]

/-- The discrepancy probability is exactly the totalvariation, including δ=0. -/
theorem maximal_coupling_error (p q : DiscreteDistribution A) :
    (maximalCoupling p q).eventMass (fun ab => ab.1 ≠ ab.2) =
      p.totalvariation q := by
  unfold eventMass
  calc
    _ = ∑' ab : A × A,
        remainderMass p q ab.1 * remainderMass q p ab.2 / p.totalvariation q := by
      apply tsum_congr
      intro ab
      by_cases h : ab.1 ≠ ab.2
      · simpa only [if_pos h, maximalCoupling] using
          maximal_coupling_mass_discrepancy p q ab
      · simpa only [if_neg h] using maximal_coupling_mass_discrepancy p q ab
    _ = p.totalvariation q := by
      rw [tsum_div_const]
      have hs := (remainder_mass_summable p q).mul_of_nonneg (remainder_mass_summable q p)
        (remainder_mass_nonneg p q) (remainder_mass_nonneg q p)
      rw [hs.tsum_prod]
      simp only [tsum_mul_left, remainder_mass_tsum, tsum_mul_right]
      rw [totalvariation_symm q p]
      by_cases hδ : p.totalvariation q = 0
      · simp [hδ]
      · exact mul_div_cancel_right₀ _ hδ

/-- The concrete coupling realizes the least possible discrepancy probability. -/
theorem maximal_coupling_optimal (p q : DiscreteDistribution A)
    (C : DiscreteDistribution (A × A))
    (hlinks : C.image Prod.fst = p) (hrechts : C.image Prod.snd = q) :
    (maximalCoupling p q).eventMass (fun ab => ab.1 ≠ ab.2) ≤
      C.eventMass (fun ab => ab.1 ≠ ab.2) := by
  rw [maximal_coupling_error]
  exact total_variation_le_coupling_error p q C hlinks hrechts

theorem maximal_coupling_exists (p q : DiscreteDistribution A) :
    ∃ C : DiscreteDistribution (A × A), C.image Prod.fst = p ∧ C.image Prod.snd = q ∧
      C.eventMass (fun ab => ab.1 ≠ ab.2) = p.totalvariation q :=
  ⟨maximalCoupling p q, maximal_coupling_left p q, maximal_coupling_right p q,
    maximal_coupling_error p q⟩

/-- A numerical totalvariation estimate directly supplies an actual coupling. -/
theorem coupling_exists_of_total_variation_le (p q : DiscreteDistribution A)
    {δ : ℝ} (hδ : p.totalvariation q ≤ δ) :
    ∃ C : DiscreteDistribution (A × A), C.image Prod.fst = p ∧ C.image Prod.snd = q ∧
      C.eventMass (fun ab => ab.1 ≠ ab.2) ≤ δ := by
  refine ⟨maximalCoupling p q, maximal_coupling_left p q,
    maximal_coupling_right p q, ?_⟩
  rw [maximal_coupling_error]
  exact hδ

#print axioms maximal_coupling_mass_has_sum
#print axioms maximal_coupling_left
#print axioms maximal_coupling_right
#print axioms maximal_coupling_mass_tv_zero
#print axioms maximal_coupling_error
#print axioms maximal_coupling_exists
#print axioms coupling_exists_of_total_variation_le

end LambertDigits.Arithmetic.Model.DiscreteDistribution
