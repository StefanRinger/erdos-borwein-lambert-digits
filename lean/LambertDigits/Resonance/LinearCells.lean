import LambertDigits.Resonance.LinearLoss
import LambertDigits.Resonance.LinearOccupancy

/-! # Coverage in cells with an adaptive pivot and a distinguished count -/

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse

variable {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}

open LambertDigits.Averages
open LambertDigits.Resonance.ZeroBlocks
open Real

private theorem reserve_bound (p : WindowPivot d) (B : ℕ)
    (κ : ℝ) (Y K : ℕ) (hK : (p.cellH Y : ℝ) / (2 * p.angleMax B) ≤ (K : ℝ)) :
    4 * (p.selection B κ Y).threshold ≤
      ((K : ℝ) * varrho d Y / 2) * fullCardLocalConstant p.varianceConstant := by
  have hρ := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hρ.le) (by norm_num : (0 : ℝ) ≤ 2))
    (fullCardLocalConstant_pos _).le)
  dsimp only [WindowPivot.selection, WindowPivot.reserveConstant]
  ring

private theorem adaptive_cells (C : ModelData d) {B : ℕ} (h : C.PaperParameters B)
    (hB : 2 ≤ B) (p : WindowPivot d) (κ : ℝ)
    (hmask : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y in atTop, ∀ (s : ℕ)
      (c : C.ActualCell Y (p.selection B κ Y)),
      ∀ j ∈ C.actualCellBase Y s (p.selection B κ Y) c.1 c.2,
      weightedEventMass (C.coupling Y s) {z | j ∉ retained C Y s (p.selection B κ Y) c z} ≤
        MembershipParameters.memberOutBound d A Y) :
    CellCoverage C B p κ := by
  obtain ⟨A,hA,hm⟩ := hmask
  refine ⟨A,hA,?_⟩
  have hmean : Tendsto (fun Y => C.mean Y (p.selection B κ Y).pivot) atTop atTop := by
    simp_rw [C.mean_eq_classWindowMass h]
    exact p.mean_tendsto
  filter_upwards [hm, occupancy C (p.selection B κ) p.varianceConstant_pos.le hmean,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.AP_size_eventually d.majorantModel,
    p.cellH_tendsto.eventually_ge_atTop 1, p.mean_le_two_cellH_sq_eventually,
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.L0_cast_tendsto
      d.majorantModel).eventually_ge_atTop (goodShiftConstant p.varianceConstant),
    p.weighted_variance_bound_eventually, p.cellWindowLength_comparable_eventually hB,
    MembershipParameters.memberOutBound_nonneg_eventually d hA]
    with Y hmask hocc hAP hH hμH hL hv hlen hloss
  intro r u P K E
  have hQ : 0 < C.Q Y := h.Q_eq.symm ▸ d.modulusNat_pos Y
  have hN : 2 * C.Q Y ≤ C.scale Y := by
    simpa only [h.Q_eq, C.scale_eq_actual h] using hAP
  have hLJ : C.L Y ≤ C.J Y := by
    rw [h.L_eq, h.J_eq]
    exact Nat.le_add_right _ _
  have hdvd : (r : ℕ) * roughPeriod (C.D Y) ∣ C.Q Y := by
    rw [h.Q_eq]
    change (r : ℕ) * roughPeriod (C.D Y) ∣ dilationCRTModulus (d.dilationNat Y)
    rw [← h.D_eq]
    exact dilation_mul_roughPeriod_dvd_modulus (C.dilation_pos r) (mem_Ioc.mp r.property).2
  have hρ : roughDensity (C.D Y) = varrho d Y := by
    rw [h.D_eq, roughDensity_eq]
    rfl
  have he : C.mean Y = d.classWindowMass (Y : ℝ) := funext (C.mean_eq_classWindowMass h Y)
  have hμ : C.mean Y P.pivot = p.mean Y := by rw [he]; rfl
  have hvar : (∑ b : NonPivot P.pivot, P.theta b ^ 2 * C.mean Y b) ≤
      p.varianceConstant * C.mean Y P.pivot := by
    have hv' := hv univ
    rw [sum_eq_pivot_add_other (p.classIndex Y)] at hv'
    rw [hμ, he]
    exact (le_add_of_nonneg_left
      (mul_nonneg (sq_nonneg _) (d.classWindowMass_nonneg _ _))).trans hv'
  have htotal : 0 ≤ P.totalMean (C.mean Y) := by
    rw [he]
    exact p.selection_totalMean_nonneg B κ Y
  have hr : 0 < varrho d Y :=
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y
  have hH' : 0 < (p.cellH Y : ℝ) := Nat.cast_pos.mpr hH
  have hK : (p.cellH Y : ℝ) / (2 * p.angleMax B) ≤ (K : ℝ) :=
    (hlen (P.effectiveMean (C.mean Y)) (P.center P.pivot) u).1
  have hKpos : 0 < K := Nat.cast_pos.mp <|
    (div_pos hH' (mul_pos (by norm_num) (p.angleMax_pos hB))).trans_le hK
  have hτ : 0 < P.threshold := mul_pos (mul_pos (p.reserveConstant_pos hB) hr) hH'
  have hres := reserve_bound p B κ Y K hK
  rw [← hρ] at hres
  have ho := hocc hQ hN hH (p.L0_pos Y) (by rw [hμ]; exact p.cellH_sq_le_mean Y)
    (by rw [hμ]; exact hμH) hL hvar (p.angle_pos hB Y) htotal hLJ r hdvd u hKpos
    _ hloss hτ hres (fun s => hmask s (r,u))
  rw [hρ] at ho
  refine le_trans (sub_le_sub ?_ ?_) ho
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg P.blocks)
    have hmodel := full_cell_model_loss_le (p.angleMax_pos hB)
      (fullCardLocalConstant_pos p.varianceConstant) hr hH' (Nat.cast_nonneg (L0 d Y)) hK
    rw [← sub_add_eq_sub_sub, ← sub_add_eq_sub_sub]
    rw [add_assoc] at hmodel
    exact sub_le_sub_left hmodel _
  · exact le_of_eq (by rw [mul_assoc _ (K : ℝ) (varrho d Y)])

theorem cell_coverage (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) {B : ℕ} (hB : 2 ≤ B)
    (θ : ℕ → ℝ) (p : WindowPivot d) (κ : ℝ)
    (hμ : ∀ᶠ Y in atTop, 0 < (masked d B θ).mean Y 0) :
    CellCoverage (masked d B θ) B p κ :=
  adaptive_cells (masked d B θ) (masked_parameters d B θ) hB p κ (mask_loss B θ hB p κ hμ)

end LambertDigits.Resonance.Lattice.Linear
