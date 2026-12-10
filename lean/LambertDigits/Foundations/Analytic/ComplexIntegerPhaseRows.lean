import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexPhysicalMatrix
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.IntegerEdgeRows

/-! the original complex phased integer matrix and its positive row majorant.
-/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]

/-- Paper: as:norm, the actual upper triangular matrix,
with the numerical phases, progression gate and vertex masks retained.
-/
def integerPhaseForward (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (center : ℕ → ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (h : ℕ) (keep : ℤ → Prop) (gate : D → ℤ → ℤ → Prop)
    (ξ : D → ℕ → ℂ) : D → Matrix V V ℂ :=
  forwardPhaseMatrix site Q tuple h gate
    (maskedSignedIntegerWeight Q u eligible g center L K extra h keep) ξ

/-- Paper: as:norm, the same actual Hermitian matrix U+U*.
-/
def integerPhaseHermitian (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (center : ℕ → ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (h : ℕ) (keep : ℤ → Prop) (gate : D → ℤ → ℤ → Prop)
    (ξ : D → ℕ → ℂ) : D → Matrix V V ℂ :=
  hermitianPhaseMatrix site Q tuple h gate
    (maskedSignedIntegerWeight Q u eligible g center L K extra h keep) ξ

/-- Paper: as:norm, vertex deletions only decrease one
actual directed edge in absolute value.
-/
theorem maskedForwardNormLeDirected (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (d q : ℕ) (n m : ℤ)
    (he : m = n + (SignedStep.mk true d q).displacement h) :
    ‖(maskedSignedIntegerWeight Q u eligible g center L K extra h keep
      ⟨true,d,q⟩ n : ℂ)‖ ≤
      |directedIntegerEdge Q u (eligible d) g (center d) L K (extra d) h d q n m| := by
  change ‖((vertexIndicator keep n *
    directedIntegerEdge Q u (eligible d) g (center d) L K (extra d) h d q n
      (n + (SignedStep.mk true d q).displacement h) *
    vertexIndicator keep (n + (SignedStep.mk true d q).displacement h) : ℝ) : ℂ)‖ ≤ _
  rw [← he]
  by_cases hn : keep n <;> by_cases hm : keep m <;>
    simp [vertexIndicator, hn, hm, Complex.norm_real, Real.norm_eq_abs]

variable (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (center : ℕ → ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (h : ℕ) (keep : ℤ → Prop) (gate : D → ℤ → ℤ → Prop)
    (ξ : D → ℕ → ℂ)

/-- Paper: as:norm, arbitrary bounded numerical phases
and the actual gates are dominated by the original forward edge sum.
-/
theorem integerPhaseForwardNormMajorant (hξ : ∀ d q, ‖ξ d q‖ ≤ 1)
    (d : D) (i j : V) :
    ‖integerPhaseForward site Q tuple u eligible g center L K extra h keep gate ξ d i j‖ ≤
      ∑ q ∈ Q, |directedIntegerEdge Q u (eligible (tuple d)) g (center (tuple d))
        L K (extra (tuple d)) h (tuple d) q (site i) (site j)| := by
  unfold integerPhaseForward forwardPhaseMatrix
  rw [← sum_coe_sort Q]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q _
  split_ifs with he
  · rw [norm_mul]
    calc
      _ ≤ 1 * ‖(maskedSignedIntegerWeight Q u eligible g center L K extra h keep
          ⟨true,tuple d,q⟩ (site i) : ℂ)‖ :=
        mul_le_mul_of_nonneg_right (hξ d q) (norm_nonneg _)
      _ ≤ _ := by
        simpa only [one_mul] using maskedForwardNormLeDirected Q u eligible g center
          L K extra h keep (tuple d) q (site i) (site j) he.1
  · simpa only [norm_zero] using abs_nonneg
      (directedIntegerEdge Q u (eligible (tuple d)) g (center (tuple d))
        L K (extra (tuple d)) h (tuple d) q (site i) (site j))

/-- Paper: as:norm, both original orientations enter the
same positive edge majorant, with no phase or gate erased from the matrix.
-/
theorem integerPhaseHermitianNormMajorant (hξ : ∀ d q, ‖ξ d q‖ ≤ 1)
    (d : D) (i j : V) :
    ‖integerPhaseHermitian site Q tuple u eligible g center L K extra h keep gate ξ d i j‖ ≤
      ∑ q ∈ Q,
        (|directedIntegerEdge Q u (eligible (tuple d)) g (center (tuple d))
          L K (extra (tuple d)) h (tuple d) q (site i) (site j)| +
        |directedIntegerEdge Q u (eligible (tuple d)) g (center (tuple d))
          L K (extra (tuple d)) h (tuple d) q (site j) (site i)|) := by
  change ‖integerPhaseForward site Q tuple u eligible g center L K extra h keep gate ξ d i j +
    star (integerPhaseForward site Q tuple u eligible g center L K extra h keep gate ξ d j i)‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_star, sum_add_distrib]
  exact add_le_add
    (integerPhaseForwardNormMajorant site Q tuple u eligible g center L K extra h keep gate ξ hξ d i j)
    (integerPhaseForwardNormMajorant site Q tuple u eligible g center L K extra h keep gate ξ hξ d j i)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.maskedForwardNormLeDirected
#print axioms LambertDigits.Foundations.Analytic.integerPhaseForwardNormMajorant
#print axioms LambertDigits.Foundations.Analytic.integerPhaseHermitianNormMajorant
