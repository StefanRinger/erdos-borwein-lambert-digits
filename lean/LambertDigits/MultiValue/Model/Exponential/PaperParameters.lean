import LambertDigits.MultiValue.Model.Exponential.ModelApproximation
import LambertDigits.MultiValue.Model.Parameters
import LambertDigits.Normality.Divergence.ModelGeometry

/-!
# The full multivalue model at the literal paper scales

The parameter certificate consists only of equalities. The actual
full-vector probability estimate is supplied by the existing colored
prime theorem through `ModelApproximation`, and all numerical conditions
are supplied by the unchanged geometry of the total active prime set.
-/

noncomputable section
open Finset Filter
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.MultiValue.Model.Exponential.ModelData

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- exact parameter functions, with no probability or
entropy estimate as a field.
-/
structure PaperParameters (B : ℕ) : Prop where
  D_eq : C.D = d.dilationNat
  L_eq : C.L = d.wordLengthNat
  J_eq : C.J = d.truncationLengthNat B
  Q_eq : C.Q = d.modulusNat
  w_eq : C.w = fun Y : ℕ => ⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊
  z_eq : C.z = fun Y : ℕ => d.activeWindowUpper (Y : ℝ)

/-- the source is the literal integer sample size.
-/
theorem scale_eq_actual {B : ℕ} (h : C.PaperParameters B) (Y : ℕ) :
    C.scale Y = d.activeSampleSizeNat Y := by
  change C.D Y * Y = d.dilationNat Y * Y
  rw [h.D_eq]

/-- the union of colored prime windows is the original
full active prime window, with the same open lower boundary.
-/
theorem allPrimes_eq_actual {B : ℕ} (h : C.PaperParameters B) (Y : ℕ) :
    C.allPrimes Y = d.activeWindowPrimes (Y : ℝ) := by
  unfold allPrimes
  rw [h.w_eq, h.z_eq]
  simpa [LambertDigits.Resonance.ZeroBlocks.activePrimeWindow, MultiValueData.activeScale,
    MultiValueData.activeMass, MultiValueData.majorantModel,
    LambertDigits.Normality.Divergence.MStarDataDiv.activeScale, MultiValueData.activeWindowUpper,
    MultiValueData.activeWindowPrimes] using
    (d.majorantModel.activeWindowPrimes_eq_filter (Y : ℝ)).symm

/-- the literal full multivalue vector has the same
uniform error as the one-color model, without a number-of-classes factor.
-/
theorem actual_model_bound_of_paperParameters {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (C.Q Y),
      countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s.val)
        (C.reference Y) ≤ 4 / d.activeScale (Y : ℝ) ^ (4 : ℕ) := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hmodel⟩ := fullVectorModel_bound_uniform
  have hNlim : Tendsto (fun Y : ℕ => (d.activeSampleSizeNat Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp d.activeSampleSizeNat_tendsto
  have hAlim : Tendsto (fun Y : ℕ => d.activeScale (Y : ℝ)) atTop atTop :=
    d.activeScale_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [hNlim.eventually_ge_atTop N₀, hAlim.eventually_ge_atTop xi₀,
    d.majorantModel.eventually_activeScale_le_loglog_sampleSize,
    d.majorantModel.eventually_modulusNat_le_sampleSize_rpow (1 / 8) (by norm_num),
    d.majorantModel.eventually_countDimension_le_cube hB,
    d.majorantModel.eventually_activePrime_model_conditions]
      with Y hN hA hlog hQ hR hP
  intro s
  change d.activeScale (Y : ℝ) ≤
    2 * Real.log (Real.log (d.activeSampleSizeNat Y : ℝ)) at hlog
  change ((d.dilationNat Y * (d.truncationLengthNat B Y + 1) + 1 : ℕ) : ℝ) ≤
    d.activeScale (Y : ℝ) ^ (3 : ℕ) at hR
  apply hmodel C Y (d.activeScale (Y : ℝ))
  · simpa only [C.scale_eq_actual h] using hN
  · exact hA
  · simpa only [C.scale_eq_actual h] using hlog
  · simpa only [h.Q_eq] using d.modulusNat_pos Y
  · simpa only [h.Q_eq, C.scale_eq_actual h] using hQ
  · simpa only [h.D_eq, h.J_eq,
      LambertDigits.Normality.Divergence.MStarDataDiv.countDimension] using hR
  · intro p hp
    have hpactual : p ∈ d.majorantModel.activeWindowPrimes (Y : ℝ) := by
      change p ∈ d.activeWindowPrimes (Y : ℝ)
      rw [← C.allPrimes_eq_actual h Y]
      exact hp
    have hp' := hP p hpactual
    change p.Prime ∧ d.activeScale (Y : ℝ) ^ (12 : ℕ) < (p : ℝ) ∧
      (p : ℝ) ≤ (d.activeSampleSizeNat Y : ℝ) ^
        ((d.activeScale (Y : ℝ) ^ (4 : ℕ))⁻¹) ∧ p.Coprime (d.modulusNat Y) at hp'
    simpa only [C.scale_eq_actual h, h.Q_eq] using hp'

/-- the actual mean total variation is nonnegative.
-/
theorem meanTV_nonneg (Y : ℕ) : 0 ≤ C.meanTV Y := by
  unfold meanTV countableTV
  positivity

/-- residue averaging retains the exact global error,
without a factor for the number of residue classes.
-/
theorem meanTV_bound_of_paperParameters {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop,
      C.meanTV Y ≤ 4 / d.activeScale (Y : ℝ) ^ (4 : ℕ) := by
  filter_upwards [C.actual_model_bound_of_paperParameters h hB] with Y hbound
  have hsum : (∑ s ∈ range (C.Q Y),
      countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s) (C.reference Y)) ≤
      ∑ _s ∈ range (C.Q Y), 4 / d.activeScale (Y : ℝ) ^ (4 : ℕ) := by
    apply sum_le_sum
    intro s hs
    exact hbound ⟨s, mem_range.mp hs⟩
  have hdiv := div_le_div_of_nonneg_right hsum
    (Nat.cast_nonneg (C.Q Y) : (0 : ℝ) ≤ C.Q Y)
  have hQne : (C.Q Y : ℝ) ≠ 0 := by
    rw [h.Q_eq]
    exact Nat.cast_ne_zero.mpr (d.modulusNat_pos Y).ne'
  simpa only [meanTV, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hQne] using hdiv

/-- the full multivalue model approximation is proved
from literal parameter equalities and divergence of total active mass.
-/
theorem modelApproximation_of_paperParameters {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) : C.ModelApproximation := by
  have hAlim : Tendsto (fun Y : ℕ => d.activeScale (Y : ℝ)) atTop atTop :=
    d.activeScale_tendsto.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun Y : ℕ => 4 / d.activeScale (Y : ℝ) ^ (4 : ℕ))
      atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp hAlim)).const_mul 4
    simpa only [mul_zero, Function.comp_def, div_eq_mul_inv] using hh
  exact squeeze_zero' (Eventually.of_forall C.meanTV_nonneg)
    (C.meanTV_bound_of_paperParameters h hB) he

end LambertDigits.MultiValue.Model.Exponential.ModelData
