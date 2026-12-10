import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.SeriesRemainder
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderEncoding

/-!
# The complete arithmetic and tail frame at the literal parameters

Only the definition of theta and its elementary eventual range remain
to be supplied by the local atom construction. Every other frame clause,
including the actual signed common tail, is proved here.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialData

variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

theorem exceptional_primes_small_of_paperParameters {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) :
    ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ C.D Y := by
  filter_upwards [ExponentialParameters.D_tendsto.eventually_ge_atTop (d.S₀.sup id)] with Y hY
  intro p hp
  rw [h.D_eq]
  exact (le_sup (f := id) hp).trans hY

theorem frame_of_paperParameters {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) (heta : TailExponent d eta) (hB : 2 ≤ B)
    (htheta : ∀ᶠ Y in atTop, 0 < C.theta Y ∧ C.theta Y < 1)
    (htail : C.tailEvent = fun Y _ n => actualCommonTailEvent d B eta Y n) :
    C.FrameworkConditions B where
  D_pos := by
    rw [h.D_eq]
    exact Eventually.of_forall ExponentialParameters.D_pos
  Q_pos := by
    rw [h.Q_eq]
    exact Eventually.of_forall ExponentialParameters.Q_pos
  dilation_dvd_modulus := by
    apply Eventually.of_forall
    intro Y r
    rw [h.Q_eq]
    apply ExponentialParameters.dilation_dvd_Q
    simpa only [← h.D_eq] using r.2
  small_dilations := by
    simpa only [h.D_eq, h.w_eq] using ExponentialParameters.D_le_w_eventually
  theta_range := htheta
  L_large := by rw [h.L_eq]; exact ExponentialParameters.ell_tendsto
  short_words := by rw [h.L_eq]; exact ExponentialParameters.ell_div_Y_tendsto_zero
  small_modulus := by
    simpa only [h.Q_eq, C.scale_eq_paper h] using ExponentialParameters.Q_div_N_tendsto_zero
  tail_small := by
    apply Eventually.of_forall
    intro Y s hs n hn hgood r
    rw [htail] at hgood
    have hr : (r : ℕ) ∈ Ioc (ExponentialParameters.D Y / 2) (ExponentialParameters.D Y) := by
      simpa only [← h.D_eq] using r.2
    simpa only [h.J_eq, h.L_eq] using actualCommonTailEvent_good d eta Y n hgood ⟨r, hr⟩
  tail_rare := by
    simpa only [htail, h.Q_eq, C.scale_eq_paper h] using actualCommonTailEvent_tendsto_zero d heta hB

theorem withPaperRemainder_paperParameters {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y) :
    (C.withPaperRemainder pivot).PaperParameter eta B where
  D_eq := h.D_eq
  L_eq := h.L_eq
  J_eq := h.J_eq
  Q_eq := h.Q_eq
  w_eq := h.w_eq
  z_eq := h.z_eq

/-- Both the actual arithmetic coefficient identity and the full model
contract are discharged for the one concrete finite rest code. -/
theorem withPaperRemainder_actual_inputs {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) (heta : TailExponent d eta) (hB : 2 ≤ B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (htheta : ∀ᶠ Y in atTop, 0 < C.theta Y ∧ C.theta Y < 1)
    (htail : C.tailEvent = fun Y _ n => actualCommonTailEvent d B eta Y n) :
    (C.withPaperRemainder pivot).coefficientsIdentity ∧
      (C.withPaperRemainder pivot).modelApproximation ∧
        (C.withPaperRemainder pivot).FrameworkConditions B := by
  have hframe := C.frame_of_paperParameters h heta hB htheta htail
  exact ⟨C.withPaperRemainder_coefficient_identity pivot hframe
      (C.exceptional_primes_small_of_paperParameters h),
    (C.withPaperRemainder pivot).model_approximation_of_paper_parameters
      (C.withPaperRemainder_paperParameters h pivot) heta.1 hB,
    C.withPaperRemainder_frame pivot hframe⟩

#print axioms exceptional_primes_small_of_paperParameters
#print axioms frame_of_paperParameters
#print axioms withPaperRemainder_actual_inputs

end LambertDigits.Resonance.Geometry.Converse.ExponentialData
