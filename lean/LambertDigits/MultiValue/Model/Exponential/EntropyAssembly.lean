import LambertDigits.MultiValue.Model.Exponential.EntropyConnection
import LambertDigits.MultiValue.Model.Growth

/-! # Limits in the actual arithmetic entropy assembly

The average signed truncation deficit is proved to tend to zero from
separate coefficient, atom, count-model, remainder and coverage inputs.
The generic signed entropy frame then yields the unchanged `IsNormal`.
The construction of the actual multi-class data supplying the six finite-model
hypotheses is not asserted by this conditional theorem.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology

namespace LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
namespace ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- Conditional assembly from the displayed actual arithmetic inputs.
-/
theorem eventually_large_classes {B : ℕ} (hframe : C.FrameConditions B) :
    ∀ᶠ Y in atTop, 2 * C.Q Y ≤ C.scale Y := by
  have hn : ∀ᶠ Y in atTop, 0 < C.scale Y := by
    filter_upwards [hframe.D_pos, eventually_gt_atTop (0 : ℕ)] with Y hD hY
    exact Nat.mul_pos hD hY
  exact eventually_two_mul_le_of_ratio_tendsto_zero C.scale C.Q hn hframe.small_modulus

/-- Conditional assembly from the displayed actual arithmetic inputs.
-/
theorem flagCost_tendsto_zero {B : ℕ} (hB : 2 ≤ B)
    (hframe : C.FrameConditions B) :
    Tendsto (fun Y => Real.log 2 / C.capacity B Y) atTop (𝓝 0) := by
  have hlog : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hup : Tendsto (fun Y => Real.log 2 / ((C.L Y : ℝ) * Real.log B)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat.comp hframe.L_large).const_mul
      (Real.log 2 / Real.log B)
    simpa only [Function.comp_apply, mul_zero] using
      h.congr (fun Y => by simp only [Function.comp_apply, div_eq_mul_inv, mul_inv_rev]; ring)
  apply squeeze_zero' _ _ hup
  · filter_upwards [hframe.D_pos, hframe.L_large.eventually_gt_atTop 0] with Y hD hL
    exact div_nonneg (Real.log_nonneg (by norm_num)) (C.capacity_pos hB hL hD).le
  · filter_upwards [hframe.D_pos, hframe.L_large.eventually_gt_atTop 0] with Y hD hL
    have hc : (1 : ℝ) ≤ (Ioc (C.D Y / 2) (C.D Y)).card := by
      have hh : 1 ≤ (Ioc (C.D Y / 2) (C.D Y)).card := by
        rw [Nat.card_Ioc]
        have hhalf := Nat.div_lt_self hD (by norm_num : 1 < 2)
        omega
      exact_mod_cast hh
    have hshort : 0 < (C.L Y : ℝ) * Real.log B :=
      mul_pos (Nat.cast_pos.mpr hL) hlog
    have hcap : (C.L Y : ℝ) * Real.log B ≤ C.capacity B Y := by
      dsimp [capacity]
      nlinarith
    exact div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hshort hcap

/-- Conditional assembly from the displayed actual arithmetic inputs.
-/
theorem actual_truncation_deficit_tendsto_zero {B : ℕ} (hB : 2 ≤ B)
    (hcoeff : C.CoefficientIdentity)
    (hmodel : C.ModelApproximation) (hrem : C.RemainderEntropy B)
    (hatom : C.LocalAtoms (by omega : 0 < B))
    (hcover : C.CardCoverage B) (hframe : C.FrameConditions B) :
    Tendsto (fun Y => averageAPSignedTruncatedCeilingDeficit (by omega : 0 < B)
      d.coeff (C.L Y) (C.J Y) (C.D Y) (C.scale Y) (C.Q Y)) atTop (𝓝 0) := by
  have hbudget := ((hcover.add hrem).add (C.flagCost_tendsto_zero hB hframe)).add hmodel
  simp only [add_zero] at hbudget
  apply squeeze_zero' _ _ hbudget
  · filter_upwards [hframe.D_pos, hframe.Q_pos, C.eventually_large_classes hframe,
      hframe.L_large.eventually_gt_atTop 0] with Y hD hQ hN hL
    exact C.actual_deficit_nonneg hB hL hD hQ hN
  · filter_upwards [hframe.D_pos, hframe.Q_pos, C.eventually_large_classes hframe,
      hframe.L_large.eventually_gt_atTop 0, hcoeff, hatom] with Y hD hQ hN hL hc ha
    exact C.actual_deficit_le_budget hB hL hD hQ hN hc ha

/-- Conditional assembly from the displayed actual arithmetic inputs.
-/
theorem isNormal_of_explicit_inputs {B : ℕ} (hB : 2 ≤ B)
    (hcoeff : C.CoefficientIdentity)
    (hmodel : C.ModelApproximation) (hrem : C.RemainderEntropy B)
    (hatom : C.LocalAtoms (by omega : 0 < B))
    (hcover : C.CardCoverage B) (hframe : C.FrameConditions B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B d.coeff) := by
  rw [LambertDigits.Resonance.Geometry.Converse.seriesValue_eq_integerCoefficientSeries]
  exact LambertDigits.Digits.Foundation.EntropyTransfer.isNormal_of_averageAP_signedTruncatedSeries_entropy hB d.coeff
    (summableSignedSeries hB ⟨d, fun _ _ => rfl⟩)
    C.D C.L C.J C.Q hframe.D_pos hframe.Q_pos hframe.L_large hframe.short_words
    hframe.small_modulus C.tailEvent hframe.tail_small hframe.tail_rare
    (C.actual_truncation_deficit_tendsto_zero hB hcoeff hmodel hrem hatom hcover hframe)

set_option pp.fullNames true
#check @eventually_large_classes
#print axioms eventually_large_classes
#check @flagCost_tendsto_zero
#print axioms flagCost_tendsto_zero
#check @actual_truncation_deficit_tendsto_zero
#print axioms actual_truncation_deficit_tendsto_zero
#check @isNormal_of_explicit_inputs
#print axioms isNormal_of_explicit_inputs

end ModelData
end LambertDigits.MultiValue.Model.Exponential
