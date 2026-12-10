import LambertDigits.MultiValue.Model.Exponential.PaperParameters
import LambertDigits.MultiValue.Model.Exponential.FiniteRemainder
import LambertDigits.MultiValue.Model.CommonTail

/-!
# Arithmetic and common-tail frame at the actual active parameters

All arithmetic, size and signed-tail clauses are proved for the multivalue
class. Only the atom-selection factor and its elementary range are supplied.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.MultiValue.Model.Exponential.ModelData

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- The fixed exceptional primes eventually lie below the true dilation cutoff.
-/
theorem exceptional_primes_small_of_paperParameters {B : ℕ}
    (h : C.PaperParameters B) :
    ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ C.D Y := by
  have hD : Tendsto d.dilationNat atTop atTop :=
    d.majorantModel.activeDilation_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [hD.eventually_ge_atTop (d.S₀.sup id)] with Y hY
  intro p hp
  rw [h.D_eq]
  exact (le_sup (f := id) hp).trans hY

/-- The complete
    arithmetic and actual common-tail frame at the literal active scales.
-/
theorem frame_of_paperParameters {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B)
    (htheta : ∀ᶠ Y in atTop, 0 < C.theta Y ∧ C.theta Y < 1)
    (htail : C.tailEvent = actualCommonTailEvent d B d.coeff) :
    C.FrameConditions B where
  D_pos := by
    rw [h.D_eq]
    exact Eventually.of_forall (fun Y => d.dilationNat_pos Y)
  Q_pos := by
    rw [h.Q_eq]
    exact Eventually.of_forall d.modulusNat_pos
  dilation_dvd_modulus := by
    apply Eventually.of_forall
    intro Y r
    rw [h.Q_eq]
    have hr : (r : ℕ) ∈ Ioc (d.dilationNat Y / 2) (d.dilationNat Y) := by
      simpa only [h.D_eq] using r.property
    exact dvd_dilationCRTModulus (by have := (mem_Ioc.mp hr).1; omega)
      (mem_Ioc.mp hr).2
  small_dilations := by
    have hD : ∀ᶠ Y : ℕ in atTop,
        (d.dilationNat Y : ℝ) ≤ d.activeScale (Y : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually d.majorantModel.eventually_activeDilation_le_scale
    filter_upwards [hD] with Y hDY
    rw [h.D_eq, h.w_eq]
    have hA : 1 ≤ d.activeScale (Y : ℝ) :=
      le_trans (by norm_num) (d.activeMass_ge_two (Y : ℝ))
    have hp : d.activeScale (Y : ℝ) ≤ d.activeScale (Y : ℝ) ^ (12 : ℕ) := by
      simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : 1 ≤ 12)
    exact Nat.le_floor (hDY.trans hp)
  theta_range := htheta
  L_large := by rw [h.L_eq]; exact d.wordLengthNat_tendsto
  short_words := by rw [h.L_eq]; exact d.wordLengthNat_div_scale_tendsto_zero
  small_modulus := by
    simpa only [h.Q_eq, C.scale_eq_actual h] using d.modulusNat_div_sampleSize_tendsto_zero
  tail_small := by
    apply Eventually.of_forall
    intro Y s hs n hn hgood r
    rw [htail] at hgood
    have hr : (r : ℕ) ∈ Ioc (d.dilationNat Y / 2) (d.dilationNat Y) := by
      simpa only [h.D_eq] using r.property
    rw [h.J_eq, h.L_eq]
    exact lt_of_not_ge (fun hbad => hgood ⟨⟨r, hr⟩, hbad⟩)
  tail_rare := by
    simpa only [htail, h.Q_eq, C.scale_eq_actual h] using
      activeCommonTailBound d hB (g := d.coeff) (fun _ _ => rfl)

/-- Replacing the dummy code by the actual finite remainder preserves every literal parameter.
-/
theorem withPaperRemainder_paperParameters {B : ℕ}
    (h : C.PaperParameters B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y) :
    (C.withPaperRemainder pivot).PaperParameters B where
  D_eq := h.D_eq
  L_eq := h.L_eq
  J_eq := h.J_eq
  Q_eq := h.Q_eq
  w_eq := h.w_eq
  z_eq := h.z_eq

/-- Closed arithmetic, complete-count comparison and tail frame
    for one and the same genuine finite remainder code.
-/
theorem withPaperRemainder_actual_inputs {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (htheta : ∀ᶠ Y in atTop, 0 < C.theta Y ∧ C.theta Y < 1)
    (htail : C.tailEvent = actualCommonTailEvent d B d.coeff) :
    (C.withPaperRemainder pivot).CoefficientIdentity ∧
      (C.withPaperRemainder pivot).ModelApproximation ∧
        (C.withPaperRemainder pivot).FrameConditions B := by
  have hframe := C.frame_of_paperParameters h hB htheta htail
  exact ⟨C.withPaperRemainder_coefficient_identity pivot hframe
      (C.exceptional_primes_small_of_paperParameters h),
    (C.withPaperRemainder pivot).modelApproximation_of_paperParameters
      (C.withPaperRemainder_paperParameters h pivot) hB,
    C.withPaperRemainder_frame pivot hframe⟩

end LambertDigits.MultiValue.Model.Exponential.ModelData
