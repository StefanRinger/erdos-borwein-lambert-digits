import LambertDigits.Partial.GaloisModel
import LambertDigits.Partial.OriginalPairConditions
import LambertDigits.Partial.ModelConsequences
import LambertDigits.Partial.LowerBounds

/-! # Natural laws for the original binary Galois Lambert series

All statements use the actual ideal Lambert value and original local
Galois data. The AS input is explicit for later discharge in LambertDigits.Distribution.
The original marked pair condition supplies the complete natural laws.
-/
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical NumberField BigOperators Topology NNReal ENNReal
universe u
namespace LambertDigits.Partial
variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Paper: cor:galois-binary (Corollary G.4), the literal pair excess
for the original odd parts tends to zero on every real scale.
-/
theorem galoisBinaryOriginalExcess (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ R : ℕ, 0 < R → Tendsto
      ((LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).paperExcess r R)
      atTop (𝓝 0) :=
  partialOriginalPaperExcess _ hAS (galoisBinaryActivityLtHalf K s hs hdegree).ne r
    (by omega)

/-- Paper: cor:galois-binary (Corollary G.4), all original marked
hitting laws, circle laws and natural word laws at every real scale.
-/
theorem galoisBinaryNaturalLaws (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) :
    (∀ R : ℕ, 0 < R → LambertDigits.Pairs.Arithmetic.OriginalJointCountingLaw
      (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree) r R atTop) ∧
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).allScaleLaw r ∧
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).naturalWordLaw r ∧
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).unrestrictedNaturalWordLaw r :=
  partialConditionalNaturalFrequencies _ r (by omega)
    (galoisBinaryOriginalExcess K hAS s hs hdegree r hr)

/-- Paper: cor:galois-binary (Corollary G.4), the original Galois
circle law through every real scale in each base 2^r, r≥1.
-/
theorem galoisBinaryAllScaleLaw (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) :
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).allScaleLaw r :=
  (galoisBinaryNaturalLaws K hAS s hs hdegree r hr).2.1

/-- Paper: cor:galois-binary (Corollary G.4), the original
conditional and unrestricted natural word laws in every power-of-two base.
-/
theorem galoisBinaryNaturalWordLaws (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) :
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).naturalWordLaw r ∧
      (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).unrestrictedNaturalWordLaw r :=
  (galoisBinaryNaturalLaws K hAS s hs hdegree r hr).2.2

/-- Paper: cor:galois-binary (Corollary G.4), all-scale phase
limits with the actual ideal Lambert value written explicitly.
-/
theorem galoisBinaryCirclePhase (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r s) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (2 ^ r) (LambertDigits.Binary.phasePeriod r s) ψ
      (LambertDigits.Applications.Classical.idealLambertValue K ((2 ^ r : ℕ) : ℝ))) atTop
      (𝓝 ((LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).circleLaw r ψ)) := by
  have hB : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
  have heq := LambertDigits.NumberFields.Galois.galois_data_series K s (by omega) hdegree (2 ^ r) hB
  simpa only [heq] using galoisBinaryAllScaleLaw K hAS s hs hdegree r hr ψ hψ

/-- Paper: cor:galois-binary (Corollary G.4), positive conditional
natural frequency at positions m+1 in the unchanged phase m modulo s/gcd(r,s).
-/
theorem galoisBinaryPhaseWordNatural (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r s)
    (L v : ℕ) (hv : v < (2 ^ r) ^ L) :
    0 < galoisBinaryWordMass K s hs hdegree r ψ L v ∧
      Tendsto (LambertDigits.Binary.phaseWordNaturalFrequency (2 ^ r) (LambertDigits.Binary.phasePeriod r s) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K ((2 ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (galoisBinaryWordMass K s hs hdegree r ψ L v)) := by
  refine ⟨galoisBinaryWordMassPositive K s hs hdegree r hr ψ L v hv, ?_⟩
  have hB : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
  have heq := LambertDigits.NumberFields.Galois.galois_data_series K s (by omega) hdegree (2 ^ r) hB
  have hh := (galoisBinaryNaturalWordLaws K hAS s hs hdegree r hr).1 ψ hψ L v
  simpa only [heq, galoisBinaryNaturalMass K s hs hdegree r hr] using hh

/-- Paper: cor:galois-binary (Corollary G.4), the unrestricted
natural frequency is exactly the finite mean of the positive original phase masses.
-/
theorem galoisBinaryWordNatural (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) (hv : v < (2 ^ r) ^ L) :
    0 < (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r s),
      galoisBinaryWordMass K s hs hdegree r ψ.val L v) / (LambertDigits.Binary.phasePeriod r s : ℝ) ∧
    Tendsto (LambertDigits.Binary.wordNaturalFrequency (2 ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((2 ^ r : ℕ) : ℝ)) L v) atTop
      (𝓝 ((∑ ψ : Fin (LambertDigits.Binary.phasePeriod r s),
        galoisBinaryWordMass K s hs hdegree r ψ.val L v) /
          (LambertDigits.Binary.phasePeriod r s : ℝ))) := by
  have hq : 0 < LambertDigits.Binary.phasePeriod r s := LambertDigits.Binary.phasePeriod_pos (by omega : 1 ≤ s)
  constructor
  · apply div_pos _ (by exact_mod_cast hq)
    apply Finset.sum_pos
    · intro ψ hψ
      exact galoisBinaryWordMassPositive K s hs hdegree r hr ψ.val L v hv
    · exact ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  · have hB : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
    have heq := LambertDigits.NumberFields.Galois.galois_data_series K s (by omega) hdegree (2 ^ r) hB
    have hh := (galoisBinaryNaturalWordLaws K hAS s hs hdegree r hr).2 L v
    simpa only [heq, galoisBinaryNaturalMass K s hs hdegree r hr] using hh

/-- Paper: cor:galois-binary (Corollary G.4), nonnormality of the
actual ideal Lambert series in each fixed base 2^r.
-/
theorem galoisBinaryNotNormal (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (s : ℕ) (hs : 2 ≤ s) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s)
    (r : ℕ) (hr : 1 ≤ r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (2 ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((2 ^ r : ℕ) : ℝ)) := by
  have hB : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
  have heq := LambertDigits.NumberFields.Galois.galois_data_series K s (by omega) hdegree (2 ^ r) hB
  simpa only [heq] using notNormalOfAllScaleLaw _ hr
    (galoisBinaryAllScaleLaw K hAS s hs hdegree r hr)

/-- Paper: cor:galois-binary (Corollary G.4), the correlation-free
literal bound `(exp(-1)-epsilon)*Y` for missed integers on every real dyadic scale.
-/
theorem galoisBinaryVoidEveryScale (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) :
    ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      (Real.exp (-1) - ε) * Y ≤ (LambertDigits.Arithmetic.Model.dyadicCount (galoisBinaryEmptyHeight K) Y : ℝ) := by
  have hh := (partialArithmeticLowerBounds
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree) 1 (by decide)).2.1
  unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.dyadicEmptySitesLowerBound at hh
  simpa only [galoisBinarySupportDensity K s hs hdegree,
    galoisBinaryEmptyHeightEq K s hs hdegree] using hh

end LambertDigits.Partial
#print axioms LambertDigits.Partial.galoisBinaryOriginalExcess
#print axioms LambertDigits.Partial.galoisBinaryNaturalLaws
#print axioms LambertDigits.Partial.galoisBinaryAllScaleLaw
#print axioms LambertDigits.Partial.galoisBinaryNaturalWordLaws
#print axioms LambertDigits.Partial.galoisBinaryCirclePhase
#print axioms LambertDigits.Partial.galoisBinaryPhaseWordNatural
#print axioms LambertDigits.Partial.galoisBinaryWordNatural
#print axioms LambertDigits.Partial.galoisBinaryNotNormal
#print axioms LambertDigits.Partial.galoisBinaryVoidEveryScale
