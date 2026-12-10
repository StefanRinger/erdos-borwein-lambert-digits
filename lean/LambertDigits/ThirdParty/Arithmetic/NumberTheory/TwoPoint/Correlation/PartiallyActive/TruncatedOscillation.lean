/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.LogBandIntegral
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.TruncatedPadding

/-! Direct partial summation on the actual moving padding band.
The fixed empty exclusion set is used throughout; no constant is allowed
to depend on the moving cutoff. -/

namespace LambertDigits.Correlation.Construction

open Finset MeasureTheory
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:anticoncentration (Lemma E.7), the exact prime endpoints. -/
theorem truncatedPaddingSupply_eq_band (L : ℝ) (hL : 0 ≤ L) :
    truncatedPaddingSupply L = modFivePrimeBand ∅ false L (Real.exp L) := by
  ext p
  constructor
  · intro hp
    apply (modFivePrimeBand_mem hL (Real.exp_pos L).le).mpr
    have hs := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hp).1).1).2
    exact ⟨truncatedPaddingSupply_lower hL hp, truncatedPaddingSupply_upper hp,
      hs, by simp⟩
  · intro hp
    obtain ⟨hlo, hhi, hs, he⟩ :=
      (modFivePrimeBand_mem hL (Real.exp_pos L).le).mp hp
    apply mem_sdiff.mpr
    constructor
    · apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨?_, hs⟩, by simp⟩
      exact mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff (Real.exp_pos L).le).mpr hhi⟩
    · intro hsmall
      exact (not_lt_of_ge (sievePrimesUpTo_le L hL p hsmall)) hlo

/-- Paper: as:anticoncentration (Lemma E.7), sharp oscillation after truncation. -/
theorem truncatedPaddingOscillation_of_theta (hP : ModFiveThetaInput) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L t : ℝ), Real.exp 1 ≤ L → |t| ≤ 2 →
      (3 / 4 : ℝ) * Real.log ((1 + L * |t|) / (1 + Real.log L * |t|)) - C ≤
        paddingOscillation (truncatedPaddingSupply L) t := by
  obtain ⟨K, hK, herror⟩ := hP.deleted_log_error ∅
  refine ⟨10 * K + 3, by positivity, fun L t hL ht => ?_⟩
  have hLp : 0 < L := (Real.exp_pos 1).trans_le hL
  have hlog : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL
  have hlogp : 0 < Real.log L := zero_lt_one.trans_le hlog
  have hlogL : Real.log L ≤ L := by
    linarith [Real.log_le_sub_one_of_pos hLp]
  have hLe : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hh := oscillatory_theta_error (deletedModFiveLogWeight ∅ false)
    (modFiveDensity false) K L (Real.exp L) t hK hL hLe ht (fun x hx => by
      rw [partialSum_deletedModFive]
      apply herror false x
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact h2.trans (hL.trans hx.1))
  have hint := oscillatoryLogSubstitutionBand t (Real.log L) L hlogp hlogL
  rw [Real.exp_log hLp] at hint
  rw [← modFivePrimeBand_oscillation, hint, ← truncatedPaddingSupply_eq_band L hLp.le] at hh
  change |paddingOscillation (truncatedPaddingSupply L) t -
      (3 / 4 : ℝ) * (∫ y in Real.log L..L, (1 - Real.cos (t * y)) / y)| ≤
        10 * K / Real.log L at hh
  have herr : 10 * K / Real.log L ≤ 10 * K := div_le_self (by positivity) hlog
  have hlower := (abs_le.mp hh).1
  have hmain := logarithmicOscillationBandLower t (Real.log L) L hlogp hlogL
  linarith

/-- Paper: as:anticoncentration (Lemma E.7), with the proved fixed-modulus input. -/
theorem truncatedPaddingOscillation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L t : ℝ), Real.exp 1 ≤ L → |t| ≤ 2 →
      (3 / 4 : ℝ) * Real.log ((1 + L * |t|) / (1 + Real.log L * |t|)) - C ≤
        paddingOscillation (truncatedPaddingSupply L) t :=
  truncatedPaddingOscillation_of_theta modFiveThetaInput

#print axioms truncatedPaddingSupply_eq_band
#print axioms truncatedPaddingOscillation_of_theta
#print axioms truncatedPaddingOscillation

end LambertDigits.Correlation.Construction
