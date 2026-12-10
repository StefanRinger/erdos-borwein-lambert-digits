import LambertDigits.Foundations.Analytic.ComplexIntegerPhaseRows
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.RetainedComplexEdges

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:directed, the retained original directed edge with its arbitrary numerical phase.
-/
def retainedPhaseEdge (Q : Finset ℕ) (u : ℕ→ℝ) (eligible : ℕ→Prop)
    (g center : ℤ→ℝ) (L K : ℝ) (extra testKeep witnessKeep : ℤ→Prop)
    (h d q : ℕ) (gate : ℤ→ℤ→Prop) (ξ : ℂ) (F G : ℤ→ℂ) (n m : ℤ) : ℂ :=
  if gate n m ∧ witnessKeep n ∧ witnessKeep m then
    ξ * F n * G m * (retainedRealEdge Q u eligible g center L K extra testKeep h d q n m : ℂ)
  else 0

/-- Paper: as:directed, exact cancellation of the two padding vertices on each phased directed edge.
-/
theorem retainedPhaseEdgeTest (Q : Finset ℕ) (u : ℕ→ℝ) (eligible : ℕ→ℕ→Prop)
    (g : ℤ→ℝ) (center : ℕ→ℤ→ℝ) (L K : ℝ) (extra : ℕ→ℤ→Prop)
    (testKeep witnessKeep : ℤ→Prop) (h d q : ℕ) (gate : ℤ→ℤ→Prop)
    (ξ : ℂ) (F G : ℤ→ℂ) (n m : ℤ) (hg : ∀z,g z≠0) :
    star (retainedComplexScalar g testKeep (fun z=>star (F z)) n) *
      (if m=n+(SignedStep.mk true d q).displacement h ∧ gate n m then
        ξ*(maskedSignedIntegerWeight Q u eligible g center L K extra h witnessKeep
          ⟨true,d,q⟩ n : ℂ) else 0) * retainedComplexScalar g testKeep G m =
      retainedPhaseEdge Q u (eligible d) g (center d) L K (extra d)
        testKeep witnessKeep h d q gate ξ F G n m := by
  have ht := retainedRealEdge_test Q u (eligible d) g (center d) L K (extra d)
    testKeep h d q n m hg F G
  by_cases he : m=n+(SignedStep.mk true d q).displacement h
  · have he' : m=n+(h*q*d:ℕ) := by simpa [SignedStep.displacement,Nat.cast_mul] using he
    change star _ * (if _ then ξ*((vertexIndicator witnessKeep n *
      directedIntegerEdge Q u (eligible d) g (center d) L K (extra d) h d q n
        (n+(SignedStep.mk true d q).displacement h) *
      vertexIndicator witnessKeep (n+(SignedStep.mk true d q).displacement h):ℝ):ℂ)
      else 0) * _ = _
    rw [← he]
    by_cases hgate : gate n m <;> by_cases hn : witnessKeep n <;> by_cases hm : witnessKeep m
    all_goals simp only [retainedPhaseEdge,vertexIndicator,eq_self,hgate,hn,hm,true_and,
      false_and,and_false,ite_true,ite_false,one_mul,mul_one,zero_mul,mul_zero,
      Complex.ofReal_zero]
    calc
      _ = ξ * (star (retainedComplexScalar g testKeep (fun z=>star (F z)) n) *
        (directedIntegerEdge Q u (eligible d) g (center d) L K (extra d) h d q n m:ℂ) *
        retainedComplexScalar g testKeep G m) := by ring
      _ = _ := by rw [ht]; ring
  · have he' : m≠n+(h*q*d:ℕ) := by simpa [SignedStep.displacement,Nat.cast_mul] using he
    simp only [he,false_and,ite_false,mul_zero,zero_mul,retainedPhaseEdge]
    rw [retainedRealEdge_support Q u (eligible d) g (center d) L K (extra d)
      testKeep h d q n m he']
    simp

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.retainedPhaseEdgeTest
