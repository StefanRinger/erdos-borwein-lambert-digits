import LambertDigits.Foundations.Analytic.RealCellProtocol

/-! The retained-pivot count depends only on the height-multiset
component eta printed in F.17.  No equality of excluded counts is needed. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset LambertDigits.Normality.Divergence LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

variable {a D L J H : ℕ} (data : MStarDataDiv a) (s : ℕ)
variable {angle μ : ℝ} {vbar : ℤ}
variable (ha : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
variable (hH : 0 < H) (hLJ : L ≤ J)
variable (W : ↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D)
variable (L0 k : ℕ) (τ : ℝ)

/-- Paper: lem:coverage (Lemma F.18), the actual retained count
of one cell is determined by that cell's height multiset alone.
-/
theorem realCellPivotCountOfHeightMultiset
    {x y : ↥(realCellReadWindow D J) → ℕ} (c : RealCellIndex D L H angle μ)
    (he : valueMultiset (realCellHeight data s ha hμ hv0 hvμ hH hLJ W L0 x c) =
      valueMultiset (realCellHeight data s ha hμ hv0 hvμ hH hLJ W L0 y c)) :
    realCellPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x c.1.property c.2.property =
      realCellPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ y c.1.property c.2.property := by
  rw [← realCellPivotCountSubtype, ← realCellPivotCountSubtype]
  exact paperCellPivotCount_univ_eq_of_multiset _ _ he _ _ _ _ _

/-- Paper: lem:coverage (Lemma F.18), P_d is determined by exactly
the printed eta consisting of the actual member-cell height multisets.
No equality or information about outside Poisson counts is required.
-/
theorem realRowPivotCountOfHeightMultisets
    {x y : ↥(realCellReadWindow D J) → ℕ}
    (he : (fun c : RealCellIndex D L H angle μ =>
        valueMultiset (realCellHeight data s ha hμ hv0 hvμ hH hLJ W L0 x c)) =
      (fun c : RealCellIndex D L H angle μ =>
        valueMultiset (realCellHeight data s ha hμ hv0 hvμ hH hLJ W L0 y c)))
    {r : ℕ} (hr : r ∈ Ioc (D / 2) D) :
    realRowPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x hr =
      realRowPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ y hr := by
  apply sum_congr rfl
  intro c hc
  exact realCellPivotCountOfHeightMultiset data s ha hμ hv0 hvμ hH hLJ W L0 k τ
    (⟨r,hr⟩,c) (congrFun he (⟨r,hr⟩,c))

end
end LambertDigits.Foundations.Analytic
