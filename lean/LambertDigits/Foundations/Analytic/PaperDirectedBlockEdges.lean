import LambertDigits.Foundations.Analytic.DirectedPaddingIdentity
import LambertDigits.Foundations.Analytic.PaperDirectedEdgeBounds
import LambertDigits.Foundations.Analytic.DirectedPrefixTesting

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:directed, exact cancellation and overlap
on the original t+1,...,t+M block, with L and no extra factor two.
-/
theorem paperDirectedBlockEqEdges (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (ξ : ℕ→ℕ→ℂ) (F G : ℤ→ℂ) (t : ℕ) :
    paperDirectedPaddingBlock h l b W L η j hh hL hW hshift ξ F G (t+1) =
      (L:ℂ)*paperEdgeBlockSum univ
        (paperDirectedStep h W L η j hh hL hW hshift)
        (fun e n => paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n
          ((n:ℤ)+paperDirectedStep h W L η j hh hL hW hshift e))
        ⌈Real.exp (103*L)⌉₊ t := by
  rw [paperDirectedPaddingIdentity]
  congr 1
  simpa only [Nat.cast_add,Nat.cast_one] using
    paperDirectedBlockForm (paperDirectedStep h W L η j hh hL hW hshift)
      (paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G)
      (paperDirectedEdgeSupport h l b W L η j hh hL hW hshift ξ F G)
      ⌈Real.exp (103*L)⌉₊ t

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperDirectedBlockEqEdges
