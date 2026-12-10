import LambertDigits.Foundations.Analytic.ComplexIntegerPhaseRows
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.MatrixAction

/-! the exact 2K and localized square estimates for complex phased integer edges.
-/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (center : ℕ → ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (h : ℕ) (keep : ℤ → Prop) (gate : D → ℤ → ℤ → Prop)
    (ξ : D → ℕ → ℂ)

/-- Paper: as:norm, the actual phased matrix is Hermitian
for arbitrary gates because the second orientation is the adjoint.
-/
theorem integerPhaseHermitianIsHermitian (d : D) :
    (integerPhaseHermitian site Q tuple u eligible g center L K extra h keep gate ξ d).IsHermitian := by
  exact Matrix.isHermitian_add_transpose_self _

/-- Paper: as:norm, the true complex matrix satisfies the
printed weighted row bound with both orientations and the same cutoff K.
-/
theorem integerPhaseHermitianWeightedRow (hinj : Function.Injective site)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hξ : ∀ d q, ‖ξ d q‖ ≤ 1) (d : D)
    (hperiod : ∀ q ∈ Q, ∀ n,
      center (tuple d) (n + (h * q * tuple d : ℕ)) = center (tuple d) n)
    (i : V) :
    ∑ j, ‖integerPhaseHermitian site Q tuple u eligible g center L K extra h keep gate ξ d i j‖ *
      g (site j) / g (site i) ≤ 2 * K * |center (tuple d) (site i)| := by
  have habs := integerPhaseHermitianNormMajorant site Q tuple u eligible g center L K extra h keep gate ξ hξ d
  calc
    _ ≤ ∑ j, (∑ q ∈ Q,
        (|directedIntegerEdge Q u (eligible (tuple d)) g (center (tuple d)) L K (extra (tuple d))
          h (tuple d) q (site i) (site j)| +
        |directedIntegerEdge Q u (eligible (tuple d)) g (center (tuple d)) L K (extra (tuple d))
          h (tuple d) q (site j) (site i)|)) * g (site j) / g (site i) := by
      apply sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (habs i j) (hg _).le) (hg _).le
    _ = ∑ q ∈ Q, ∑ j,
        (|directedIntegerEdge Q u (eligible (tuple d)) g (center (tuple d)) L K (extra (tuple d))
          h (tuple d) q (site i) (site j)| +
        |directedIntegerEdge Q u (eligible (tuple d)) g (center (tuple d)) L K (extra (tuple d))
          h (tuple d) q (site j) (site i)|) * g (site j) / g (site i) := by
      simp only [sum_mul, sum_div]
      rw [sum_comm]
    _ ≤ ∑ q ∈ Q, 2 * |center (tuple d) (site i)| *
        retainedPaddingAtom Q u (eligible (tuple d)) g L K (extra (tuple d)) (site i) q := by
      apply sum_le_sum
      intro q hq
      simp only [add_mul, add_div, sum_add_distrib]
      have hf := directedIntegerEdge_forward_row Q u (eligible (tuple d)) g (center (tuple d))
        L K (extra (tuple d)) h (tuple d) site hinj hL.le hu hg q hq i
      have hb := directedIntegerEdge_backward_row Q u (eligible (tuple d)) g (center (tuple d))
        L K (extra (tuple d)) h (tuple d) site hinj hL.le hu hg hperiod q hq i
      exact (add_le_add hf hb).trans_eq (by ring)
    _ = 2 * |center (tuple d) (site i)| *
        (∑ q ∈ Q, retainedPaddingAtom Q u (eligible (tuple d)) g L K (extra (tuple d)) (site i) q) :=
      (mul_sum ..).symm
    _ ≤ 2 * |center (tuple d) (site i)| * K := mul_le_mul_of_nonneg_left
      (retainedPaddingAtom_sum_le Q u (eligible (tuple d)) g L K (extra (tuple d)) _ hL hK)
      (by positivity)
    _ = _ := by ring

/-- Paper: as:norm, the true center is constant on every
nonzero complex matrix entry even with arbitrary numerical phases.
-/
theorem integerPhaseHermitianCenterInvariant (hξ : ∀ d q, ‖ξ d q‖ ≤ 1) (d : D)
    (hperiod : ∀ q ∈ Q, ∀ n,
      center (tuple d) (n + (h * q * tuple d : ℕ)) = center (tuple d) n)
    (i j : V)
    (hij : integerPhaseHermitian site Q tuple u eligible g center L K extra h keep gate ξ d i j ≠ 0) :
    center (tuple d) (site i) = center (tuple d) (site j) := by
  by_contra hc
  have hz (q : ℕ) (hq : q ∈ Q) (n m : ℤ)
      (hnm : center (tuple d) n ≠ center (tuple d) m) :
      directedIntegerEdge Q u (eligible (tuple d)) g (center (tuple d)) L K
        (extra (tuple d)) h (tuple d) q n m = 0 := by
    unfold directedIntegerEdge
    split_ifs with he
    · exact (hnm (by rw [he.2.1, hperiod q hq n])).elim
    · rfl
  have hb := integerPhaseHermitianNormMajorant site Q tuple u eligible g center L K extra h keep gate ξ hξ d i j
  have he : (∑ q ∈ Q,
        (|directedIntegerEdge Q u (eligible (tuple d)) g (center (tuple d))
          L K (extra (tuple d)) h (tuple d) q (site i) (site j)| +
        |directedIntegerEdge Q u (eligible (tuple d)) g (center (tuple d))
          L K (extra (tuple d)) h (tuple d) q (site j) (site i)|)) = 0 := by
    apply sum_eq_zero
    intro q hq
    rw [hz q hq _ _ hc, hz q hq _ _ (Ne.symm hc)]
    simp
  rw [he] at hb
  exact hij (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

/-- Paper: as:norm, the single actual phased operator
has norm at most 2K under the printed center bound.
-/
theorem integerPhaseOperatorNorm (hinj : Function.Injective site)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hξ : ∀ d q, ‖ξ d q‖ ≤ 1) (d : D)
    (hperiod : ∀ q ∈ Q, ∀ n,
      center (tuple d) (n + (h * q * tuple d : ℕ)) = center (tuple d) n)
    (hcenter : ∀ n, |center (tuple d) n| ≤ 1) :
    ‖matrixOperator (integerPhaseHermitian site Q tuple u eligible g center L K extra h keep gate ξ d)‖ ≤
      2 * K := by
  let A := integerPhaseHermitian site Q tuple u eligible g center L K extra h keep gate ξ d
  apply weighted_operator_norm_le (matrixOperator A) A (matrixOperator_apply A)
    (fun i => g (site i)) (fun i => |center (tuple d) (site i)|) (2 * K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _) (fun i => hcenter _)
  · intro i j
    dsimp only [A]
    have he := (integerPhaseHermitianIsHermitian site Q tuple u eligible g center L K extra h keep gate ξ d).apply i j
    rw [← he, norm_star]
  · intro i j hij
    exact congrArg abs (integerPhaseHermitianCenterInvariant site Q tuple u eligible g center L K extra h keep gate ξ hξ d hperiod i j hij)
  · exact integerPhaseHermitianWeightedRow site Q tuple u eligible g center L K extra h keep gate ξ hinj hL hK hu hg hξ d hperiod

/-- Paper: as:norm, the localized square bound keeps the
actual arithmetic center instead of replacing it by a scalar everywhere.
-/
theorem integerPhaseLocalizedSquare (hinj : Function.Injective site)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hξ : ∀ d q, ‖ξ d q‖ ≤ 1) (d : D)
    (hperiod : ∀ q ∈ Q, ∀ n,
      center (tuple d) (n + (h * q * tuple d : ℕ)) = center (tuple d) n)
    (v : V → ℂ) :
    ∑ i, ‖∑ j, integerPhaseHermitian site Q tuple u eligible g center L K extra h keep gate ξ d i j * v j‖ ^ 2 ≤
      (2 * K) ^ 2 * ∑ i, |center (tuple d) (site i)| ^ 2 * ‖v i‖ ^ 2 := by
  apply weighted_matrix_localized_square _ (fun i => g (site i))
    (fun i => |center (tuple d) (site i)|) (2*K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _)
  · intro i j
    have he := (integerPhaseHermitianIsHermitian site Q tuple u eligible g center L K extra h keep gate ξ d).apply i j
    rw [← he, norm_star]
  · intro i j hij
    exact congrArg abs (integerPhaseHermitianCenterInvariant site Q tuple u eligible g center L K extra h keep gate ξ hξ d hperiod i j hij)
  · exact integerPhaseHermitianWeightedRow site Q tuple u eligible g center L K extra h keep gate ξ hinj hL hK hu hg hξ d hperiod

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.integerPhaseHermitianIsHermitian
#print axioms LambertDigits.Foundations.Analytic.integerPhaseHermitianWeightedRow
#print axioms LambertDigits.Foundations.Analytic.integerPhaseHermitianCenterInvariant
#print axioms LambertDigits.Foundations.Analytic.integerPhaseOperatorNorm
#print axioms LambertDigits.Foundations.Analytic.integerPhaseLocalizedSquare
