import LambertDigits.Foundations.Analytic.DirectedPaddingEdge
import LambertDigits.Foundations.Analytic.ProjectedPaddingExpansion

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

variable {D V:Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    (site:V→ℤ) (Q:Finset ℕ) (tuple:D→ℕ) (u:ℕ→ℝ) (eligible:ℕ→ℕ→Prop)
    (g:ℤ→ℝ) (center:ℕ→ℤ→ℝ) (L K:ℝ) (extra:ℕ→ℤ→Prop)
    (h:ℕ) (witnessKeep testKeep:ℤ→Prop) (gate:D→ℤ→ℤ→Prop)
    (ξ:D→ℕ→ℂ) (F G:ℤ→ℂ)

/-- Paper: as:directed, the exact phased entry tested against the original vertex factors.
-/
theorem integerPhaseEntryTest (hg:∀n,g n≠0) (d:D) (i j:V) :
    star (retainedComplexScalar g testKeep (fun n=>star (F n)) (site i)) *
      integerPhaseForward site Q tuple u eligible g center L K extra h witnessKeep gate ξ d i j *
      retainedComplexScalar g testKeep G (site j) =
      ∑q:Q,retainedPhaseEdge Q u (eligible (tuple d)) g (center (tuple d)) L K
        (extra (tuple d)) testKeep witnessKeep h (tuple d) q.val (gate d) (ξ d q.val)
        F G (site i) (site j) := by
  unfold integerPhaseForward forwardPhaseMatrix
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl
  intro q _
  exact retainedPhaseEdgeTest Q u eligible g center L K extra testKeep witnessKeep
    h (tuple d) q.val (gate d) (ξ d q.val) F G (site i) (site j) hg

/-- Paper: as:directed, the actual matrix sum expands into all original phased edges.
-/
theorem finitePhaseEdgeReorder
    (edge:D×Q→V→V→ℂ) :
    (∑i,∑j,∑d,∑q:Q,edge (d,q) i j)=∑e:D×Q,∑i,∑j,edge e i j := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑i,∑d,∑j,∑q:Q,edge (d,q) i j := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = ∑d,∑i,∑j,∑q:Q,edge (d,q) i j := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      calc
        _ = ∑i,∑q:Q,∑j,edge (d,q) i j := by
          apply sum_congr rfl
          intro i _
          rw [sum_comm]
        _ = _ := sum_comm

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.integerPhaseEntryTest
#print axioms LambertDigits.Foundations.Analytic.finitePhaseEdgeReorder
