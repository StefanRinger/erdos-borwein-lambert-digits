import LambertDigits.NumberFields.Galois.ResonanceNaturalWords
import LambertDigits.Foundations.Canonical.Binary.NormalPhases

/-! Model and nonnormality consequences for the unchanged partially active series.
The Fourier contradiction is copied from the general part of
LambertDigits.NumberFields.Galois.ResonanceSequences, with the filter atTop throughout.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace LambertDigits.Partial

/-- Paper: thm:res-partial (Theorem 3.19(ii)), nonnormality of the
original arithmetic series from its original all-scale circle law.
-/
theorem notNormalOfAllScaleLaw {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    {r : ℕ} (hr : 1 ≤ r) (hall : d.allScaleLaw r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) := by
  have hq := LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t
  have hB : 2 ≤ c ^ r := d.two_le_c.trans (Nat.le_self_pow (by omega) c)
  intro hn
  have hzero := LambertDigits.Binary.normal_fourier_phase_scale hB hn hq 0
    (by norm_num : (1 : ℤ) ≠ 0)
  have hlim := LambertDigits.Binary.phase_fourier_limit_of_weak _ _ _ _
    (𝒴 := Set.univ) (by simpa using hall 0 hq) 1
  simp only [Filter.principal_univ, inf_top_eq] at hlim
  exact (d.circleModelProperties hr 0 hq).2.2 (tendsto_nhds_unique hlim hzero)

/-- Paper: thm:res-partial (Theorem 3.19(i)), the exact integer mark
and original source phase have their ordinary density at every cutoff.
-/
alias partialMarkDensity := LambertDigits.NumberFields.Galois.PartiallyActiveData.markProportion_tendsto

/-- Paper: thm:res-partial (Theorem 3.19(i)), model probability,
atomlessness and nonvanishing of the first Fourier coefficient require
no correlation assumption.
-/
alias partialCircleModel := LambertDigits.NumberFields.Galois.PartiallyActiveData.circleModelProperties

end LambertDigits.Partial
