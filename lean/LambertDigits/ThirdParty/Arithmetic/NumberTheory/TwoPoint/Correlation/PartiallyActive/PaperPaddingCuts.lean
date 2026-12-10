/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaddingStateMask

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:graph (Lemma E.9), the full bin cut includes all available squarefree divisors. -/
noncomputable def paperPaddingBinMask (Qp : Finset ℕ) (L K η : ℝ) (j : ℤ)
    (d : ℕ) (a : Qp → Bool) : Prop :=
  paddingBinMass Qp a η (Real.log d) j ≤ K / L

/-- Paper: as:graph (Lemma E.9), exactly the degree and full-bin factors of `t_j`. -/
noncomputable def paperPaddingExtra (Qp : Finset ℕ) (L K η : ℝ) (j : ℤ)
    (d : ℕ) (n : ℤ) : Prop :=
  paddingMaskExtra Qp L (paperPaddingBinMask Qp L K η j) d n

/-- Paper: as:graph (Lemma E.9), literal integer interpretation of the full-bin cut. -/
theorem paperPaddingExtra_literal (Qp : Finset ℕ) (hQp : ∀ p ∈ Qp, p.Prime)
    (L K η : ℝ) (j : ℤ) (d : ℕ) (n : ℤ) (hη : 0 < η) :
    paperPaddingExtra Qp L K η j d n ↔
      actualPaddingDegreeCut Qp L n ∧ integerPaddingBinMass Qp n η (Real.log d) j ≤ K / L := by
  unfold paperPaddingExtra paddingMaskExtra paperPaddingBinMask
  rw [paddingBinMass_eq_literal Qp hQp, literalPaddingBinMass_integer Qp hQp n η (Real.log d) j hη]

/-- Paper: as:graph (Lemma E.9), the full cut depends only on the padding residue coordinates. -/
theorem paperPaddingExtra_residue_congr (Qp : Finset ℕ) (L K η : ℝ) (j : ℤ)
    (d : ℕ) (n m : ℤ) (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    paperPaddingExtra Qp L K η j d n ↔ paperPaddingExtra Qp L K η j d m := by
  have hb : (fun p : Qp => decide ((p.val : ℤ) ∣ n)) =
      (fun p : Qp => decide ((p.val : ℤ) ∣ m)) := by
    funext p
    apply decide_eq_decide.mpr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hnm p p.property]
  unfold paperPaddingExtra paddingMaskExtra
  rw [actualPaddingDegreeCut_residue_congr Qp L n m hnm, hb]

/-- Paper: as:graph (Lemma E.9), the bounded internal row mass is dominated by the full `ρ_j`. -/
theorem paddingDensity_le_fullBin (Qp Q : Finset ℕ) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (eligible : ℕ → Prop) (n : ℤ) (η c : ℝ) (j : ℤ)
    (he : ∀ q, eligible q → actualPaddingBin η c j q) :
    paddingDensity Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) n ≤
      integerPaddingBinMass Qp n η c j := by
  apply le_trans _ (actualPaddingDensity_le_integerBin Qp Q hQ n η c j)
  unfold paddingDensity
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum
  intro q hq
  by_cases hel : eligible q
  · by_cases hd : (q : ℤ) ∣ n
    · simp [hel, hd, he q hel]
    · simp [hd]
  · simp only [hel, false_and, ite_false]
    split_ifs
    · exact actualPaddingCoefficient_nonneg q
    · exact le_rfl

/-- Paper: as:graph (Lemma E.9), no additional bounded-degree bin cut is introduced by the trace kernel. -/
theorem integerEdgeKeep_paperPaddingExtra (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (eligible : ℕ → Prop) (L K η : ℝ) (j : ℤ) (d : ℕ) (n : ℤ)
    (hη : 0 < η) (he : ∀ q, eligible q → actualPaddingBin η (Real.log d) j q) :
    integerEdgeKeep Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
      (paperPaddingExtra Qp L K η j d) n ↔ paperPaddingExtra Qp L K η j d n := by
  constructor
  · exact fun h => h.2
  · intro hm
    refine ⟨?_, hm⟩
    exact (paddingDensity_le_fullBin Qp Q hQ eligible n η (Real.log d) j he).trans
      ((paperPaddingExtra_literal Qp hQp L K η j d n hη).mp hm).2

#print axioms paperPaddingExtra_literal
#print axioms paperPaddingExtra_residue_congr
#print axioms paddingDensity_le_fullBin
#print axioms integerEdgeKeep_paperPaddingExtra

end LambertDigits.Correlation.Construction
