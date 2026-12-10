import LambertDigits.Foundations.Analytic.PaperFullDeletionComplex
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPaddingCuts

noncomputable section
open Finset LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:parametric and as:deletion (Proposition and Lemma),
the full-rho deletion condition is exactly the Paper padding cut together
with the original tuple-degree and witness conditions.
-/
theorem fullDeletionKeepPaper {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (hQ : ∀p∈Q,p.Prime) (η L K W : ℝ) (hη : 0<η)
    (bad : ℤ→ℤ→Prop) (j : ℤ) (d : ℕ) (n : ℤ) :
    fullDeletionKeep P Q η (fun d => Real.log d) L K W bad j d n ↔
      paperPaddingExtra Q L K η j d n ∧
        (actualPaddingDegree (primeTuplePool P) n : ℝ) ≤ 6*W*J ∧ ¬bad j n := by
  rw [fullDeletionKeep, integerEdgeKeep, actualPaddingDensity_eq_integerBin,
    paperPaddingExtra_literal Q hQ L K η j d n hη]
  tauto

/-- Paper: as:parametric and as:directed (Proposition and Lemma),
the complex deletion edge is exactly the retained trace edge; no bounded-rho
substitute occurs on either side.
-/
theorem fullDeletionRetainedPaperEdge {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (hQ : ∀p∈Q,p.Prime) (hR : R⊆retainedPrimeDivisors Q)
    (η L K W : ℝ) (hη : 0<η)
    (eligible : ℤ→ℕ→ℕ→Prop) (h : ℕ) (gate : ℕ→ℤ→ℤ→Prop)
    (bad : ℤ→ℤ→Prop) (j : ℤ) (d q : ℕ) (n m : ℤ)
    (he : ∀q,eligible j d q → actualPaddingBin η (Real.log d) j q) :
    retainedNumericalEdge P R Q actualPaddingCoefficient (eligible j) L K W
      (paperPaddingExtra Q L K η j) h gate (fun z => ¬bad j z) d q n m =
    fullDeletionRetainedEdge P R Q η (fun d => Real.log d) L K W
      eligible h gate bad j d q n m := by
  have hkn := integerEdgeKeep_paperPaddingExtra Q R hQ hR (eligible j d)
    L K η j d n hη he
  have hkm := integerEdgeKeep_paperPaddingExtra Q R hQ hR (eligible j d)
    L K η j d m hη he
  have hgn := fullDeletionKeepPaper P Q hQ η L K W hη bad j d n
  have hgm := fullDeletionKeepPaper P Q hQ η L K W hη bad j d m
  have hdn : paperPaddingExtra Q L K η j d n → actualPaddingDegreeCut Q L n :=
    fun hn => ((paperPaddingExtra_literal Q hQ L K η j d n hη).mp hn).1
  have hdm : paperPaddingExtra Q L K η j d m → actualPaddingDegreeCut Q L m :=
    fun hm => ((paperPaddingExtra_literal Q hQ L K η j d m hη).mp hm).1
  simp only [retainedNumericalEdge, retainedLiouvilleEdge, fullDeletionRetainedEdge,
    uncutNumericalEdge, hkn, hkm, hgn, hgm]
  rw [← ite_and, ← ite_and]
  congr 1
  apply propext
  change ((gate d n m ∧ ¬bad j n ∧ ¬bad j m) ∧
    (((actualPaddingDegree (primeTuplePool P) n : ℝ) ≤ 6*W*J ∧ actualPaddingDegreeCut Q L n) ∧
      ((actualPaddingDegree (primeTuplePool P) m : ℝ) ≤ 6*W*J ∧ actualPaddingDegreeCut Q L m) ∧
      q∈R ∧ m=n+(h*q*d:ℕ) ∧ eligible j d q ∧ (q:ℤ)∣n ∧
      paperPaddingExtra Q L K η j d n ∧ paperPaddingExtra Q L K η j d m)) ↔ _
  tauto

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.fullDeletionKeepPaper
#print axioms LambertDigits.Foundations.Analytic.fullDeletionRetainedPaperEdge
