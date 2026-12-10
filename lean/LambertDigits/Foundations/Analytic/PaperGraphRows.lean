import LambertDigits.Foundations.Analytic.PaperGraphRowMatrix

/-! the original complex Paper B_d satisfies the literal weighted rows and 2K bound.
-/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:norm, the actual tuple center is constant
along each original numerical edge, independently of its phase and masks.
-/
theorem paperTupleCenterPeriodic (h : ℕ) (W L : ℝ) (d : graphTuples W L)
    (q : ℕ) (n : ℤ) :
    centeredTuple (graphTupleProduct W L d).primeFactors
      (n+(h*q*graphTupleProduct W L d:ℕ)) =
      centeredTuple (graphTupleProduct W L d).primeFactors n := by
  exact centeredTuple_padding_periodic _ h _ (fun p hp => Nat.dvd_of_mem_primeFactors hp) q n

/-- Paper: as:norm, the actual finite tuple center is bounded by one.
-/
theorem paperTupleCenterAbsBound (W L : ℝ) (d : graphTuples W L) (n : ℤ) :
    |centeredTuple (graphTupleProduct W L d).primeFactors n| ≤ 1 :=
  centeredTuple_abs_le_one _ (fun p hp => Nat.prime_of_mem_primeFactors hp) n

variable (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (arithmeticOrigin progressionOrigin : ℤ)

/-- Paper: as:norm, both orientations of the actual Paper
matrix have weighted total at most 2K times the unchanged center.
-/
theorem paperHermitianWeightedRow (hξ : ∀ d q, ‖ξ d q‖ ≤ 1)
    (d : graphTuples W L) (i : Fin ⌈Real.exp (103*L)⌉₊) :
    ∑ k, ‖paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
        arithmeticOrigin progressionOrigin d i k‖ *
      actualPaddingVertex (truncatedPaddingSupply L) ((k.val:ℤ)+arithmeticOrigin) /
      actualPaddingVertex (truncatedPaddingSupply L) ((i.val:ℤ)+arithmeticOrigin) ≤
      2 * Real.exp (4*primeSupplyCount W L) *
        |centeredTuple (graphTupleProduct W L d).primeFactors ((i.val:ℤ)+arithmeticOrigin)| := by
  rw [paperHermitianEqIntegerPhase]
  dsimp only
  apply integerPhaseHermitianWeightedRow
  · intro i k he
    apply Fin.ext
    exact_mod_cast add_right_cancel he
  · exact zero_lt_one.trans_le hL
  · exact (Real.exp_pos _).le
  · intro q _
    exact actualPaddingCoefficient_nonneg q
  · exact actualPaddingVertex_pos _
  · intro d q
    exact hξ _ _
  · intro q _ n
    exact paperTupleCenterPeriodic h W L d q n

/-- Paper: as:norm, every actual complex Paper B_d has
operator norm at most 2K, for all numerical phases of modulus at most one.
-/
theorem paperHermitianOperatorNorm (hξ : ∀ d q, ‖ξ d q‖ ≤ 1)
    (d : graphTuples W L) :
    ‖matrixOperator (paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
      arithmeticOrigin progressionOrigin d)‖ ≤ 2 * Real.exp (4*primeSupplyCount W L) := by
  rw [paperHermitianEqIntegerPhase]
  dsimp only
  apply integerPhaseOperatorNorm
  · intro i k he
    apply Fin.ext
    exact_mod_cast add_right_cancel he
  · exact zero_lt_one.trans_le hL
  · exact (Real.exp_pos _).le
  · intro q _
    exact actualPaddingCoefficient_nonneg q
  · exact actualPaddingVertex_pos _
  · intro d q
    exact hξ _ _
  · intro q _ n
    exact paperTupleCenterPeriodic h W L d q n
  · exact paperTupleCenterAbsBound W L d

/-- Paper: as:norm, the actual Paper operator has the
localized 4K² estimate with its original arithmetic center at every site.
-/
theorem paperHermitianLocalizedSquare (hξ : ∀ d q, ‖ξ d q‖ ≤ 1)
    (d : graphTuples W L) (v : EuclideanSpace ℂ (Fin ⌈Real.exp (103*L)⌉₊)) :
    ‖matrixOperator (paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
      arithmeticOrigin progressionOrigin d) v‖ ^ 2 ≤
      4 * (Real.exp (4*primeSupplyCount W L)) ^ 2 *
        ∑ i, |centeredTuple (graphTupleProduct W L d).primeFactors
          ((i.val:ℤ)+arithmeticOrigin)| ^ 2 * ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [matrixOperator_apply]
  have hb : (∑ i, ‖∑ k, paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
        arithmeticOrigin progressionOrigin d i k * v k‖ ^ 2) ≤
      (2 * Real.exp (4*primeSupplyCount W L)) ^ 2 *
        ∑ i, |centeredTuple (graphTupleProduct W L d).primeFactors
          ((i.val:ℤ)+arithmeticOrigin)| ^ 2 * ‖v i‖ ^ 2 := by
    rw [paperHermitianEqIntegerPhase]
    dsimp only
    apply integerPhaseLocalizedSquare
    · intro i k he
      apply Fin.ext
      exact_mod_cast add_right_cancel he
    · exact zero_lt_one.trans_le hL
    · exact (Real.exp_pos _).le
    · intro q _
      exact actualPaddingCoefficient_nonneg q
    · exact actualPaddingVertex_pos _
    · intro d q
      exact hξ _ _
    · intro q _ n
      exact paperTupleCenterPeriodic h W L d q n
  convert hb using 1 <;> ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperTupleCenterPeriodic
#print axioms LambertDigits.Foundations.Analytic.paperTupleCenterAbsBound
#print axioms LambertDigits.Foundations.Analytic.paperHermitianWeightedRow
#print axioms LambertDigits.Foundations.Analytic.paperHermitianOperatorNorm
#print axioms LambertDigits.Foundations.Analytic.paperHermitianLocalizedSquare
