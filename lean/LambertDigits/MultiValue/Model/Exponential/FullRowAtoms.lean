import LambertDigits.MultiValue.Model.Exponential.FullRowsIdentity
import LambertDigits.MultiValue.Model.Exponential.RealTowerAtoms

/-! # Transporting the actual full-card word atom to its Poisson source

This file connects the exact ambient
multiclass row sum, its signed real-size tower and the literal recorded
Poisson fiber. The support identity has been proved; it is not an extra
observable-identification hypothesis.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical

variable {rank : ℕ} {pivot : Fin rank}
variable {κ D ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable [Fintype ι] [DecidableEq ι]
variable {A : κ → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
variable {J : ℕ} (G : CellReadGeometry A D ι J)

/-- any finite tower bound, such as
`full_card_word_tower_probability_le`, bounds the actual simultaneous
word on its literal full-source fiber. Impossible fibers have zero mass
and need no artificial conditional distribution.
-/
theorem full_actual_row_fiber_joint_le_of_tower_bound
    {values theta mean : Fin rank → ℝ} {angle : ℝ} {B : ℕ}
    (hvalues : ∀ b, 0 < values b) (hmean : ∀ b, 0 ≤ mean b)
    (hB : 0 < B) (wordLength : ℕ)
    (htheta : theta pivot = 1)
    (hlog : ∀ b, Real.log (values pivot) * theta b = Real.log (values b))
    (hbaseLog : Real.log (values pivot) * angle = Real.log (B : ℝ))
    (center : Fin rank → ℤ) (exponent : ∀ c, A c → Fin rank → ℤ)
    (cards : ∀ c, A c → MultiCard pivot)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (γ : D → ℝ) (hγ : ∀ d, γ d ≠ 0)
    (hcoefficient : ∀ c u, coefficient (G.owner c) (G.jmap c u) =
      γ (G.owner c) * ∏ b : Fin rank, values b ^ exponent c u b)
    (outside : FullOutsideCounts (rank := rank) A G.loc)
    (word : D → Fin (B ^ wordLength)) (cap : ℝ)
    (hfinite : 0 < ∑ σ : CellPermutations A,
        fullCellAssignmentProduct A mean (fullCountOffset G angle center pivot) cards σ →
      (∑ σ ∈ univ.filter (realRowWordTarget A hB wordLength G.owner (values pivot)
        (fun v => cardSize theta center (cards v.1 v.2))
        (fullMemberMantissa G (values pivot) angle theta exponent center)
        (fullNormalizedOuter G values B coefficient outside γ) γ word),
        fullCellAssignmentProduct A mean (fullCountOffset G angle center pivot) cards σ) /
        (∑ σ : CellPermutations A,
          fullCellAssignmentProduct A mean (fullCountOffset G angle center pivot) cards σ) ≤ cap) :
    weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
      {x | x ∈ fullCardFiber A G.loc (fullCountOffset G angle center pivot) cards outside ∧
        fullActualRowCode G hB wordLength values coefficient x = word} ≤
      weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
        (fullCardFiber A G.loc (fullCountOffset G angle center pivot) cards outside) * cap := by
  apply fullCardFiber_joint_le_of_supported_probability A hmean G.loc G.loc_injective
    (fullCountOffset G angle center pivot) cards outside
    (fullActualRowCode G hB wordLength values coefficient)
    (fun σ d => wordCodeFin hB wordLength (realTowerRowValue A G.owner (values pivot)
      (fun v => cardSize theta center (cards v.1 v.2))
      (fullMemberMantissa G (values pivot) angle theta exponent center)
      (fullNormalizedOuter G values B coefficient outside γ) γ σ d))
    (fun σ hσ => fullActualRowCode_eq_realTower_on_support G hvalues hB wordLength
      htheta hlog hbaseLog center exponent cards coefficient γ hγ hcoefficient outside σ hσ)
    word cap
  intro ht
  have hevent : (fun σ : CellPermutations A =>
      (fun d => wordCodeFin hB wordLength (realTowerRowValue A G.owner (values pivot)
        (fun v => cardSize theta center (cards v.1 v.2))
        (fullMemberMantissa G (values pivot) angle theta exponent center)
        (fullNormalizedOuter G values B coefficient outside γ) γ σ d)) = word) =
      realRowWordTarget A hB wordLength G.owner (values pivot)
        (fun v => cardSize theta center (cards v.1 v.2))
        (fullMemberMantissa G (values pivot) angle theta exponent center)
        (fullNormalizedOuter G values B coefficient outside γ) γ word := by
    funext σ
    exact propext funext_iff
  have hfilter := Finset.filter_congr (s := (univ : Finset (CellPermutations A)))
    (fun σ _ => Iff.of_eq (congrFun hevent σ))
  rw [hfilter]
  exact hfinite ht

#print axioms full_actual_row_fiber_joint_le_of_tower_bound

end LambertDigits.MultiValue.Model.Exponential
