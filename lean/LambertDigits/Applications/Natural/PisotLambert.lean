import LambertDigits.Normality.Divergence.PisotEndpoints
import LambertDigits.Normality.Divergence.Dichotomy
import LambertDigits.Pisot.Transfer.PowersOfTwo
import LambertDigits.Applications.Natural.PisotBinaryLaw

/-! # The Lambert series in every Pisot base

The only use of the fully active correlation theorem is the binary branch.
All other integral bases use the closed divergence dichotomy, and the
nonintegral branch uses the full greedy Parry theorem from.
-/

noncomputable section

namespace LambertDigits.Applications.Natural

/-- Paper: cor:pisot-lambert-complete (Corollary 3.16), integral branch.
Only base two uses the fully active AS input. -/
theorem pisotLambertIntegerClassification (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Pisot.Transfer.erdosBorweinBeta (B : ℝ)) ↔
      ¬ LambertDigits.Pisot.Transfer.IsPositivePowerOfTwo (B : ℝ) := by
  by_cases htwo : B = 2
  · subst B
    constructor
    · intro hn
      exact False.elim ((erdosBorweinNotNormalFromNaturalWordLaw hAS)
        (by simpa only [LambertDigits.Pisot.Transfer.erdosBorweinBeta_natCast] using hn))
    · intro hpow
      exact False.elim (hpow ⟨1, by decide, by norm_num⟩)
  · rw [LambertDigits.Pisot.Transfer.erdosBorweinBeta_natCast,
      ← LambertDigits.Resonance.ZeroBlocks.seriesValue_tau_eq_erdosBorwein hB]
    exact (LambertDigits.Normality.Divergence.theoremDichotomy (by decide : 2 ≤ 2)
      (by omega : 3 ≤ B)
      (LambertDigits.Normality.Divergence.isMStarDiv_of_isMStar
        LambertDigits.Resonance.ZeroBlocks.tauCoefficients_isMStar)).trans
      (LambertDigits.Pisot.Transfer.multiplicativelyIndependent_two_iff hB)

/-- Paper: cor:pisot-lambert-complete (Corollary 3.16).
Normality is the full greedy expansion's genericity for the Parry measure;
the existing integer-base equivalence identifies it with ordinary normality. -/
theorem pisotLambertClassification (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Transfer.erdosBorweinBeta β) ↔
      ¬ LambertDigits.Pisot.Transfer.IsPositivePowerOfTwo β := by
  classical
  by_cases hint : LambertDigits.Pisot.Geometry.IsIntegerBase β
  · obtain ⟨B, hB, rfl⟩ := LambertDigits.Pisot.Geometry.exists_natCast_of_isIntegerBase hβ hint
    exact (LambertDigits.Pisot.Geometry.isBetaNormal_natCast_iff B hB _).trans
      (pisotLambertIntegerClassification hAS B hB)
  · have hnormal := LambertDigits.Normality.Divergence.pisotLambertNormal β hβ
      (LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hβ hint)
    have hpow := LambertDigits.Pisot.Transfer.not_isPositivePowerOfTwo_of_not_integer hint
    exact ⟨fun _ => hpow, fun _ => hnormal⟩

/-- Paper: cor:pisot-lambert-complete (Corollary 3.16), the companion-orbit
form of the same complete classification. -/
theorem pisotLambertTorusClassification (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Transfer.erdosBorweinBeta β) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
      ¬ LambertDigits.Pisot.Transfer.IsPositivePowerOfTwo β :=
  (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).symm.trans
    (pisotLambertClassification hAS β hβ)

end LambertDigits.Applications.Natural
