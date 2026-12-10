import LambertDigits.NumberFields.Binary.Law.ResonanceNaturalWords
import LambertDigits.Foundations.Canonical.Binary.NormalPhases

/-! Model and nonnormality consequences for the unchanged partially active series.
The existing Fourier contradiction is applied with the filter atTop throughout. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace LambertDigits.NumberFields.Binary.Law

/-- the actual circle-law conclusion.
-/
theorem notNormalOfAllScaleLaw {c t : ℕ} (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)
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

/-- the actual circle-law conclusion.
-/
alias partialMarkDensity := LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.markProportion_tendsto

/-- the actual circle-law conclusion.
-/
alias partialCircleModel := LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.circleModelProperties

end LambertDigits.NumberFields.Binary.Law
