import LambertDigits.Pisot.Geometry.TorusAssembly

/-! # Integer lattice separation and carries for the targets argument

Paper: Section F.26, `lem:targets`, and the coordinate control used by
`lem:cubes`. The constant is the maximum of the absolute ROW SUMS of
the integer matrix. The elementwise norm of `Matrix` is never used as
an operator norm.

These are the elementary lattice-separation and finite carry-recursion
steps only. They assert neither the complete targets lemma nor the
itinerary-cardinality estimate (M2).

The statements concern only the lattice and carry bounds.
-/

noncomputable section

open Finset
open scoped Matrix

namespace LambertDigits.Pisot.Geometry

variable {ι : Type*} [Fintype ι]

/-- Integer coordinates strictly between minus one and one vanish. -/
theorem integerVector_eq_zero_of_abs_lt_one (z : ι → ℤ)
    (hz : ∀ i, |(z i : ℝ)| < 1) : z = 0 := by
  funext i
  change z i = 0
  have hlo : (-1 : ℤ) < z i := by exact_mod_cast (abs_lt.mp (hz i)).1
  have hhi : z i < (1 : ℤ) := by exact_mod_cast (abs_lt.mp (hz i)).2
  omega

/-- A nonzero lattice vector cannot have real supremum norm below one. -/
theorem integerVector_eq_zero_of_norm_lt_one (z : ι → ℤ)
    (hz : ‖(fun i => (z i : ℝ))‖ < 1) : z = 0 := by
  apply integerVector_eq_zero_of_abs_lt_one z
  intro i
  have hi := (norm_le_pi_norm (fun i => (z i : ℝ)) i).trans_lt hz
  simpa only [Real.norm_eq_abs] using hi

/-- The absolute row sum, in the real coefficient field. -/
def integerMatrixRowMass (A : Matrix ι ι ℤ) (i : ι) : ℝ :=
  ∑ j, |(A i j : ℝ)|

/-- The supremum of the row sums. This is the induced maximum-norm
constant; it is not the elementwise supremum norm of the matrix. -/
def integerMatrixMaxRowMass (A : Matrix ι ι ℤ) : ℝ :=
  ‖fun i => integerMatrixRowMass A i‖

theorem integerMatrixRowMass_nonneg (A : Matrix ι ι ℤ) (i : ι) :
    0 ≤ integerMatrixRowMass A i :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem integerMatrixRowMass_le_max (A : Matrix ι ι ℤ) (i : ι) :
    integerMatrixRowMass A i ≤ integerMatrixMaxRowMass A := by
  calc
    _ = |integerMatrixRowMass A i| :=
      (abs_of_nonneg (integerMatrixRowMass_nonneg A i)).symm
    _ = ‖integerMatrixRowMass A i‖ := (Real.norm_eq_abs _).symm
    _ ≤ _ := norm_le_pi_norm (fun j => integerMatrixRowMass A j) i

/-- Coordinate control of the actual real matrix action, using its row sum. -/
theorem integerMatrix_mulVec_sub_coordinate_le
    (A : Matrix ι ι ℤ) (r r' : ι → ℝ) (i : ι) :
    |((A.map (Int.castRingHom ℝ) *ᵥ r) i - r' i)| ≤
      integerMatrixRowMass A i * ‖r‖ + ‖r'‖ := by
  have hr (j : ι) : |r j| ≤ ‖r‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm r j
  have hr' : |r' i| ≤ ‖r'‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm r' i
  have hrow : |(A.map (Int.castRingHom ℝ) *ᵥ r) i| ≤
      integerMatrixRowMass A i * ‖r‖ := by
    change |∑ j, (A i j : ℝ) * r j| ≤ (∑ j, |(A i j : ℝ)|) * ‖r‖
    calc
      _ ≤ ∑ j, |(A i j : ℝ) * r j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(A i j : ℝ)| * ‖r‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  exact (abs_sub _ _).trans (add_le_add hrow hr')

/-- A common upper bound for the absolute row sums controls the maximum
norm of `A*r-r'`. No matrix-norm convention is implicit in this statement. -/
theorem integerMatrix_mulVec_sub_norm_le_of_row_bound
    (A : Matrix ι ι ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hrow : ∀ i, integerMatrixRowMass A i ≤ K) (r r' : ι → ℝ) :
    ‖A.map (Int.castRingHom ℝ) *ᵥ r - r'‖ ≤ K * ‖r‖ + ‖r'‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K * ‖r‖ + ‖r'‖)).mpr
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  exact (integerMatrix_mulVec_sub_coordinate_le A r r' i).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg r)) le_rfl)

/-- The explicit maximum row sum supplies the preceding bound automatically. -/
theorem integerMatrix_mulVec_sub_norm_le
    (A : Matrix ι ι ℤ) (r r' : ι → ℝ) :
    ‖A.map (Int.castRingHom ℝ) *ᵥ r - r'‖ ≤
      integerMatrixMaxRowMass A * ‖r‖ + ‖r'‖ :=
  integerMatrix_mulVec_sub_norm_le_of_row_bound A (integerMatrixMaxRowMass A)
    (norm_nonneg _) (integerMatrixRowMass_le_max A) r r'

/-- The targets argument's actual integer carry vanishes. Its two real
errors have maximum norm below `1/J`, and the row-sum budget is below one. -/
theorem integerCarry_eq_zero_of_row_bound
    (A : Matrix ι ι ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hrow : ∀ i, integerMatrixRowMass A i ≤ K)
    (J : ℕ) (z : ι → ℤ) (r r' : ι → ℝ)
    (hgrid : (1 + K) / (J : ℝ) < 1)
    (hr : ‖r‖ < 1 / (J : ℝ)) (hr' : ‖r'‖ < 1 / (J : ℝ))
    (hcarry : (fun i => (z i : ℝ)) = A.map (Int.castRingHom ℝ) *ᵥ r - r') :
    z = 0 := by
  apply integerVector_eq_zero_of_norm_lt_one z
  rw [hcarry]
  calc
    _ ≤ K * ‖r‖ + ‖r'‖ :=
      integerMatrix_mulVec_sub_norm_le_of_row_bound A K hK hrow r r'
    _ < K * (1 / (J : ℝ)) + 1 / (J : ℝ) :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hr.le hK) hr'
    _ = (1 + K) / (J : ℝ) := by ring
    _ < 1 := hgrid

/-- Version using only the actual matrix, with its explicit row-sum constant. -/
theorem integerCarry_eq_zero
    (A : Matrix ι ι ℤ) (J : ℕ) (z : ι → ℤ) (r r' : ι → ℝ)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1)
    (hr : ‖r‖ < 1 / (J : ℝ)) (hr' : ‖r'‖ < 1 / (J : ℝ))
    (hcarry : (fun i => (z i : ℝ)) = A.map (Int.castRingHom ℝ) *ᵥ r - r') :
    z = 0 :=
  integerCarry_eq_zero_of_row_bound A (integerMatrixMaxRowMass A)
    (norm_nonneg _) (integerMatrixRowMass_le_max A) J z r r'
    hgrid hr hr' hcarry

/-- A finite integer recurrence with zero initial vector and zero carries
vanishes on its entire stated prefix. -/
theorem integerRecurrence_zero_of_carries_zero
    (A : Matrix ι ι ℤ) (n : ℕ → ι → ℤ) (L : ℕ)
    (hzero : n 0 = 0)
    (hstep : ∀ k : ℕ, k < L → n (k + 1) - A *ᵥ n k = 0) :
    ∀ k : ℕ, k ≤ L → n k = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact hzero
  | succ k ih =>
    intro hk
    have hnk : n k = 0 := ih (by omega)
    have hrec : n (k + 1) = A *ᵥ n k := sub_eq_zero.mp (hstep k (by omega))
    simpa only [hnk, Matrix.mulVec_zero] using hrec

/-- The finite carry recursion in `lem:targets`, with all small-error and
real/integer compatibility hypotheses explicit. The case `L = 0` is included. -/
theorem integerCarryRecursion_eq_zero
    (A : Matrix ι ι ℤ) (n : ℕ → ι → ℤ) (r : ℕ → ι → ℝ) (L J : ℕ)
    (hzero : n 0 = 0)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1)
    (hr : ∀ k : ℕ, k ≤ L → ‖r k‖ < 1 / (J : ℝ))
    (hcarry : ∀ k : ℕ, k < L →
      (fun i => ((n (k + 1) - A *ᵥ n k) i : ℝ)) =
        A.map (Int.castRingHom ℝ) *ᵥ r k - r (k + 1)) :
    ∀ k : ℕ, k ≤ L → n k = 0 := by
  apply integerRecurrence_zero_of_carries_zero A n L hzero
  intro k hk
  exact integerCarry_eq_zero A J (n (k + 1) - A *ᵥ n k) (r k) (r (k + 1))
    hgrid (hr k (by omega)) (hr (k + 1) (by omega)) (hcarry k hk)

end LambertDigits.Pisot.Geometry

end

#print axioms LambertDigits.Pisot.Geometry.integerVector_eq_zero_of_norm_lt_one
#print axioms LambertDigits.Pisot.Geometry.integerMatrix_mulVec_sub_coordinate_le
#print axioms LambertDigits.Pisot.Geometry.integerMatrix_mulVec_sub_norm_le
#print axioms LambertDigits.Pisot.Geometry.integerCarry_eq_zero
#print axioms LambertDigits.Pisot.Geometry.integerCarryRecursion_eq_zero
