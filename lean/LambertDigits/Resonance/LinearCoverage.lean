import LambertDigits.Resonance.LinearMean

/-! # Normalization of the marked occupancy estimate -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters
open LambertDigits.Resonance.Geometry.Converse

private theorem score_bound {N L J I E cost loss step angle b B gain S : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hstep : 0 < step) (ha : 0 < angle)
    (hb : 0 < b) (hB : b * angle = B) (hg : 0 ≤ gain)
    (hcost : cost * step ≤ loss)
    (hcount : N * (J * (I * (1 - E)) - cost * L) ≤ S) :
    (J * I * step / (angle * L) * (1 - E) - loss / angle) *
      (gain / (step * b)) ≤ S * gain / (N * L * B) := by
  apply le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (div_le_div_of_nonneg_right hcost ha.le) _) (by positivity))
  rw [← hB]
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcount hg) (by positivity))
  exact le_of_eq (by field_simp)

variable {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}

private theorem normalized (C : ModelData d) (Y : ℕ) (P : SelectionParameters 2)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hL : 0 < C.L Y) (hD : 0 < Fintype.card (C.Dilation Y))
    {ρ α pout E b B gain : ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) (hp : 0 ≤ pout) (hτ : P.threshold = α * ρ * P.H)
    (hb : 0 < b) (hB : b * P.angle = B) (hg : 0 ≤ gain)
    (hcell : ∀ r : C.Dilation Y, ∀ c : ↥(C.actualCellNumbers Y P),
      (P.blocks : ℝ) * (1 - E) - (1 + (P.blocks : ℝ) / P.threshold) *
        (cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c : ℝ) *
          ρ * pout ≤ cellMean C Y P (r, c)) :
    ((((C.actualCellNumbers Y P).card : ℝ) * P.blocks * (P.gap + P.L0) /
      (P.angle * C.L Y)) * (1 - E) -
      fullCoverageMaskLoss α pout ρ (P.gap + P.L0) / P.angle) *
      (gain / ((P.gap + P.L0) * b)) ≤
      meanCount C Y P * gain / ((Fintype.card (C.Dilation Y) : ℝ) * C.L Y * B) := by
  have hτ' : 0 < P.threshold := by rw [hτ]; positivity
  let cost := (1 + (P.blocks : ℝ) / P.threshold) * ρ * pout
  have hc : 0 ≤ cost := by unfold cost; positivity
  have hfit : cost * (P.gap + P.L0) ≤ fullCoverageMaskLoss α pout ρ (P.gap + P.L0) := by
    unfold cost
    rw [hτ]
    exact full_mask_cost_le hα hp hρ (Nat.cast_pos.mpr hH) P.blocks_fit
  apply score_bound (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr hL)
    (add_pos_of_pos_of_nonneg P.gap_pos (Nat.cast_nonneg _)) hangle hb hB hg hfit
  rw [← Fintype.card_coe]
  apply meanCount_lower C Y P hangle htotal hH hc
  intro r c
  refine le_trans (le_of_eq ?_) (hcell r c)
  unfold cost
  ring

theorem coverage (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) {B : ℕ} (hB : 2 ≤ B)
    (p : WindowPivot d) {κ atomConstant : ℝ} (hκ : 0 < κ) (hc : 0 < atomConstant)
    (hcell : CellCoverage (masked d B (p.atomTheta κ atomConstant)) B p κ) :
    (paperData d B (p.atomTheta κ atomConstant)
      (pivot d B (p.atomTheta κ atomConstant) (p.selection B κ))).CardCoverage B := by
  let θ := p.atomTheta κ atomConstant
  let C := masked d B θ
  have h : C.PaperParameters B := masked_parameters d B θ
  obtain ⟨A, hA, hcells⟩ := hcell
  apply ModelData.cardCoverage_of_meanScore_lower _ B _
    (p.coverageScoreLower_tendsto_one hB hκ hA hc)
  filter_upwards [hcells, p.atomTheta_between_zero_one_eventually hκ hc,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.AP_size_eventually d.majorantModel,
    p.cellH_tendsto.eventually_gt_atTop 0, d.wordLengthNat_tendsto.eventually_gt_atTop 0,
    MembershipParameters.memberOutBound_nonneg_eventually d hA]
    with Y hlocal hθ hAP hH hL hp
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact d.modulusNat_pos Y
  have hN : 2 * C.Q Y ≤ C.scale Y := by
    rw [h.Q_eq, C.scale_eq_actual h]
    exact hAP
  have hD : 0 < Fintype.card (C.Dilation Y) := by
    rw [Fintype.card_coe, Nat.card_Ioc, h.D_eq]
    have := d.dilationNat_pos Y
    omega
  have hmean := funext (C.mean_eq_classWindowMass h Y)
  have ht : 0 ≤ (p.selection B κ Y).totalMean (C.mean Y) := by
    rw [hmean]
    exact p.selection_totalMean_nonneg B κ Y
  have hgain : 0 ≤ log (1 / θ Y) := (log_pos ((one_lt_div hθ.1).mpr hθ.2)).le
  have hg := normalized C Y (p.selection B κ Y) (p.angle_pos hB Y) ht hH
    (show 0 < C.L Y by rw [h.L_eq]; exact hL) hD
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y)
    (p.reserveConstant_pos hB) hp rfl (p.log_base_pos Y) (p.selection_base_log B κ Y)
    hgain (E := p.coverageModelLoss B Y) hlocal
  rw [meanScore_eq Y d B θ (p.selection B κ) hQ hN]
  rw [ModelData.actualCellNumbers, hmean, h.L_eq, Fintype.card_coe] at hg
  exact hg

#print axioms coverage

end LambertDigits.Resonance.Lattice.Linear
