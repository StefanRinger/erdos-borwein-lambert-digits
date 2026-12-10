import LambertDigits.NumberFields.Ideals.IdealMultiValue
import LambertDigits.MultiValue.Model.Support
import LambertDigits.Normality.Divergence.ActiveScales

/-! # Positive density gives the literal positive mass share

A positive class Mertens coefficient
dominates a fixed fraction of the full active mass. The comparison uses
the proved full-prime upper bound and retains the offset two in `A(x)`.
-/

noncomputable section
open Filter
open scoped Topology NumberField
universe u

namespace LambertDigits.MultiValue.Model.MultiValueData

variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

/-- a positive Mertens coefficient yields a genuine mass share.
-/
theorem hasPositiveMassShare_of_activeMertens (b : Fin r) {κ : ℝ}
    (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens (d.P b) κ) :
    d.HasPositiveMassShare b := by
  obtain ⟨C, hC, hM⟩ := hM
  have hupper : ∀ᶠ x : ℝ in atTop,
      d.activeMass x ≤ 2 * Real.log (Real.log x) :=
    d.supportModel.eventually_activeScale_le_two_log_log
  have hlog : Tendsto (fun x : ℝ => κ * Real.log (Real.log x)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hκ
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  refine ⟨κ / 4, by positivity, ?_⟩
  filter_upwards [hupper, hM, hlog.eventually_ge_atTop (2 * C)] with x hu hm hl
  change |d.classMass b x - κ * Real.log (Real.log x)| ≤ C at hm
  have hs := mul_le_mul_of_nonneg_left hu (show 0 ≤ κ / 4 by positivity)
  nlinarith [(abs_le.mp hm).1]

/-- the proved universal Abel-to-Mertens transfer supplies the share.
-/
theorem hasPositiveMassShare_of_primeAbelBound (b : Fin r) {κ : ℝ}
    (hκ : 0 < κ) (hA : LambertDigits.Applications.Classical.PrimeAbelBound (d.P b) κ) :
    d.HasPositiveMassShare b :=
  d.hasPositiveMassShare_of_activeMertens b hκ
    (LambertDigits.Applications.Classical.activeMertens_of_primeAbelBound _ _ hA)

end LambertDigits.MultiValue.Model.MultiValueData

namespace LambertDigits.NumberFields.Ideals

variable (K : Type u) [Field K] [NumberField K]

/-- a positive coefficient for an actual class implies (P).
-/
theorem idealPrimeClass_hasPositiveMassShare (b : Fin (Module.finrank ℚ K)) {κ : ℝ}
    (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens (idealPrimeClass K b) κ) :
    (idealMultiValueData K).HasPositiveMassShare b :=
  (idealMultiValueData K).hasPositiveMassShare_of_activeMertens b hκ hM

theorem idealPrimeClass_hasPositiveMassShare_of_abel
    (b : Fin (Module.finrank ℚ K)) {κ : ℝ}
    (hκ : 0 < κ) (hA : LambertDigits.Applications.Classical.PrimeAbelBound (idealPrimeClass K b) κ) :
    (idealMultiValueData K).HasPositiveMassShare b :=
  (idealMultiValueData K).hasPositiveMassShare_of_primeAbelBound b hκ hA

end LambertDigits.NumberFields.Ideals
