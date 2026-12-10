import LambertDigits.NumberFields.Galois.ResonanceNaturalWords
import LambertDigits.Foundations.Canonical.Binary.ProxyFullSupport

/-! # Positive word masses of the original partially active model

The full-support theorem for arbitrary GeneralLocalData is consumed
through the already proved equality of local model distributions.
This argument concerns only the model and does not replace the original
arithmetic circle law by a fully active arithmetic law.
-/
noncomputable section
open Filter MeasureTheory
open MeasureTheory.Measure
open scoped Classical Topology NNReal ENNReal
namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), cor:galois-binary
(Corollary G.4), cor:galois-ternary (Corollary G.6), and
cor:galois-pure-resonance (Corollary G.7): equality of the actual local
model distributions, without an arithmetic-law substitution.
Source: LambertDigits.NumberFields.Galois.PartiallyActiveData.circleLaw_eq_proxy.
-/
theorem originalCircleLawEqProxy {r : ℕ} (hr : 1 ≤ r) (ψ : ℕ) :
    d.circleLaw r ψ = LambertDigits.Binary.proxyCircleLaw (r := r) d.fullyActiveFactors ψ := by
  apply Subtype.ext
  exact d.circleMeasure_eq_proxy hr ψ

/-- Paper: thm:res-partial (Theorem 3.19(ii)), cor:galois-binary
(Corollary G.4), cor:galois-ternary (Corollary G.6), and
cor:galois-pure-resonance (Corollary G.7): the full support of every
actual model phase follows from the existing general Poisson theorem.
Source: LambertDigits.NumberFields.Galois.PartiallyActiveData.circleMeasure_isOpenPosMeasure.
-/
theorem originalCircleMeasureOpenPos {r : ℕ} (hr : 1 ≤ r) (ψ : ℕ) :
    IsOpenPosMeasure (d.circleMeasure r ψ) := by
  rw [d.circleMeasure_eq_proxy hr ψ]
  exact LambertDigits.Binary.proxyCircleMeasure_isOpenPosMeasure
    d.fullyActiveFactors d.two_le_c hr d.one_le_t ψ

/-- Paper: thm:res-partial (Theorem 3.19(ii)), cor:galois-binary
(Corollary G.4), cor:galois-ternary (Corollary G.6), and
cor:galois-pure-resonance (Corollary G.7): every original model word
has positive mass, via proxyCircleLaw_word_mass_pos.
Source: LambertDigits.NumberFields.Galois.PartiallyActiveData.circleLaw_word_mass_pos.
-/
theorem originalCircleWordMassPositive {r : ℕ} (hr : 1 ≤ r)
    (ψ L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < ((d.circleLaw r ψ
      (LambertDigits.Digits.Laws.circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
        (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ) := by
  rw [originalCircleLawEqProxy d hr ψ]
  exact LambertDigits.Binary.proxyCircleLaw_word_mass_pos d.fullyActiveFactors
    d.two_le_c hr d.one_le_t ψ L v hv

/-- Paper: thm:res-partial (Theorem 3.19(ii)), positivity is preserved
by the exact sign reflection used in the original natural word law.
-/
theorem originalSignedCircleMeasureOpenPos {r : ℕ} (hr : 1 ≤ r) (ψ : ℕ) (α : ℝ) :
    IsOpenPosMeasure
      (LambertDigits.Digits.Laws.signedCircleLaw α (d.circleLaw r ψ) : Measure UnitAddCircle) := by
  letI : IsOpenPosMeasure (d.circleMeasure r ψ) := originalCircleMeasureOpenPos d hr ψ
  by_cases hα : 0 ≤ α
  · rw [LambertDigits.Digits.Laws.signedCircleLaw, if_pos hα]
    change IsOpenPosMeasure (d.circleMeasure r ψ)
    infer_instance
  · rw [LambertDigits.Digits.Laws.signedCircleLaw, if_neg hα, LambertDigits.Digits.Laws.reflectedCircleLaw,
      FiniteMeasure.toMeasure_map]
    change IsOpenPosMeasure (Measure.map Neg.neg (d.circleMeasure r ψ))
    exact (continuous_neg : Continuous (Neg.neg : UnitAddCircle → UnitAddCircle)).isOpenPosMeasure_map
      (μ := d.circleMeasure r ψ) neg_surjective

/-- Paper: thm:res-partial (Theorem 3.19(ii)), every word has positive
mass in the exact original natural-frequency law, including signed data.
-/
theorem originalNaturalWordMassPositive {r : ℕ} (hr : 1 ≤ r)
    (ψ L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < d.naturalWordMass r ψ L v := by
  let μ := LambertDigits.Digits.Laws.signedCircleLaw
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) (d.circleLaw r ψ)
  letI : IsOpenPosMeasure (μ : Measure UnitAddCircle) :=
    originalSignedCircleMeasureOpenPos d hr ψ _
  have hB : (0 : ℝ) < (c ^ r : ℕ) := by
    exact_mod_cast pow_pos (by have hc := d.two_le_c; omega : 0 < c) r
  have hden : (0 : ℝ) < ((c ^ r : ℕ) : ℝ) ^ L := pow_pos hB L
  have hlow : (0 : ℝ) ≤ (v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L := by positivity
  have hgap : (v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L <
      ((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L :=
    div_lt_div_of_pos_right (by linarith) hden
  have hupp : ((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L ≤ 1 := by
    apply (div_le_one hden).mpr
    exact_mod_cast (by omega : v + 1 ≤ (c ^ r) ^ L)
  have hpos := LambertDigits.Binary.circleCylinder_pos_of_isOpenPosMeasure
    (μ : Measure UnitAddCircle) hlow hgap hupp
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

end LambertDigits.Partial
#print axioms LambertDigits.Partial.originalCircleLawEqProxy
#print axioms LambertDigits.Partial.originalCircleMeasureOpenPos
#print axioms LambertDigits.Partial.originalCircleWordMassPositive
#print axioms LambertDigits.Partial.originalSignedCircleMeasureOpenPos
#print axioms LambertDigits.Partial.originalNaturalWordMassPositive
