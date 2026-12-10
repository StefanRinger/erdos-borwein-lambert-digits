import LambertDigits.Partial.ActiveFieldComparison
import LambertDigits.NumberFields.Galois.ResonanceWindowFamily
import LambertDigits.NumberFields.Galois.ResonanceResidueClassesMoments

/-! # Natural positive excess for the actual joint residue field

The model and target are exactly those of the original active source.
The ordinary pointwise additive-shift estimate supplies the input.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Partial
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois LambertDigits.NumberFields.Galois.PartiallyActiveField LambertDigits.NumberFields.Galois.PartiallyActiveMarkField
open LambertDigits.NumberFields.Galois.PartiallyActiveWindow
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), actual jointly marked
active-model P2 excess at every real scale. This is the common-field
input for the true cutoff-series CAP window law.
-/
theorem activeModelPairExcessOfHighInput
    (hhigh : UniformHighFrequencyInput d.activeProxyHighSum)
    (r C L : ℕ) (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L) (hrL : r ∣ L)
    (hC : d.activeOmegaData.C ≤ (C : ℝ)) :
    Tendsto (fun Y => max 0
      (((modelFamily d.activeOmegaData r C Y (1 / 2)
          (residueClassesLabel r C L hL Y (1 / 2))).Ptwo -
        (modelFamily d.activeOmegaData r C Y (1 / 2)
          (residueClassesLabel r C L hL Y (1 / 2))).qTarget
            (ResidueClassField.target (t := t) r C L Y (1 / 2))) /
        LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2))) atTop (𝓝 0) := by
  let F := fun Y => modelFamily d.activeOmegaData r C Y (1 / 2)
    (residueClassesLabel r C L hL Y (1 / 2))
  apply d.active_residue_classes_ptwo_positive_excess r C L hr hL hC le_rfl
    F (fun Y => ResidueClassField.target (t := t) r C L Y (1 / 2))
  · exact modelFamily_eventually d.activeOmegaData r C (1 / 2)
      (fun Y => residueClassesLabel r C L hL Y (1 / 2))
  · exact activeResidueCollisionExcessOfHighInput d hhigh hr hL htL hrL
  · apply ResidueClassField.square_moment hr (by have := d.one_le_t; omega) hL C
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      le_rfl F
    exact Eventually.of_forall (fun Y s => modelFamily_pi d.activeOmegaData r C Y
      (1 / 2) (residueClassesLabel r C L hL Y (1 / 2)) s)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the nonhalf AS source
closes the P2 excess of the actual jointly labelled active source field.
-/
theorem activeModelPairExcessTendsto
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ))
    (r C L : ℕ) (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L) (hrL : r ∣ L)
    (hC : d.activeOmegaData.C ≤ (C : ℝ)) :
    Tendsto (fun Y => max 0
      (((modelFamily d.activeOmegaData r C Y (1 / 2)
          (residueClassesLabel r C L hL Y (1 / 2))).Ptwo -
        (modelFamily d.activeOmegaData r C Y (1 / 2)
          (residueClassesLabel r C L hL Y (1 / 2))).qTarget
            (ResidueClassField.target (t := t) r C L Y (1 / 2))) /
        LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2))) atTop (𝓝 0) :=
  activeModelPairExcessOfHighInput d (partialUniformHighFrequencyInput d hAS hhalf)
    r C L hr hL htL hrL hC

end LambertDigits.Partial
