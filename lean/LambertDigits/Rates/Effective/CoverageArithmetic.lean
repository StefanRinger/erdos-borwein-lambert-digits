import LambertDigits.Rates.Effective.Mask
import LambertDigits.Rates.Effective.CoverageSource
import LambertDigits.Rates.ArithmeticCoverageBudget
import LambertDigits.Rates.BasicRates

/-! # Finite arithmetic coverage and its explicit mask constant

`thm:rate`, condition Q5. The same actual remainder,
common center and selected-card count are used at a single scale.
-/
noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Effective

/-- The actual cell length has finite bounds once the height exceeds
twice the logarithmic angle. -/
theorem cellWindowLength_comparable_at {a : ℕ} (d : MStarDataDiv a)
    {angle : ℝ} (hangle : 0 < angle) (Y : ℕ)
    (hH : 2 * angle ≤ (cellH d Y : ℝ)) (hHone : 1 ≤ cellH d Y)
    (center k : ℤ) :
    (cellH d Y : ℝ) / (2 * angle) ≤
        (cellWindowLength angle (mu d Y) center (cellH d Y) k : ℝ) ∧
      (cellWindowLength angle (mu d Y) center (cellH d Y) k : ℝ) ≤
        (1 / angle + 1) * (cellH d Y : ℝ) := by
  have h := cellWindowLength_bounds hangle (mu d Y) center (cellH d Y) k
  have htwo : (2 : ℝ) ≤ (cellH d Y : ℝ) / angle :=
    (le_div_iff₀ hangle).mpr (by linarith)
  constructor
  · have he : (cellH d Y : ℝ) / (2 * angle) = ((cellH d Y : ℝ) / angle) / 2 := by ring
    rw [he]
    linarith
  · exact cellWindowLength_le_mul_height hangle (mu d Y) center hHone k

variable {a : ℕ} {d : MStarDataDiv a}

/-- Finite global coverage of the original source. The supplied mask
inequality is exactly the conclusion of `actual_member_loss_at`; its
numerical constant is fixed at `30`. -/
theorem actual_global_coverage_at (C : ModelData d) {B : ℕ}
    (h : HasOptimizedParameters C B) {angle : ℝ} (ha : 0 < angle)
    (Y : ℕ) (K : ℝ) (hμ : 144 ≤ mu d Y)
    (hHangle : 2 * angle ≤ (cellH d Y : ℝ))
    (hAP : 2 * Q d Y ≤ N d Y) (hv : (vbar d Y : ℝ) < mu d Y)
    (hmask : ∀ s ∈ range (C.Q Y), ∀ r : C.Dilation Y,
      ∀ j : ↥(Ioc 0 (C.J Y)), RoughAt (C.D Y) (ceilIndex (r : ℕ) s + (j : ℕ)) →
        weightedEventMass (C.coupling Y s)
          {z | ¬C.PaperMember Y s (C.remainder Y s z.1)
            (vbar d Y) (L0 d K Y) r j} ≤ memberOutBound d 30 K Y)
    (k : ℕ) :
    coverageCountLower C Y angle (L0 d K Y) k (memberOutBound d 30 K Y) ≤
      C.actualMeanPivotCount Y angle (vbar d Y) (L0 d K Y) k
        (reserveThreshold d angle Y) * (k + L0 d K Y : ℕ) /
          ((Fintype.card (C.Dilation Y) : ℝ) * C.L Y) := by
  have hH : 0 < cellH d Y := poissonCellHeight_pos_of_large (by linarith : 36 ≤ mu d Y)
  have hK := cellWindowLength_comparable_at d ha Y hHangle (by omega : 1 ≤ cellH d Y)
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact Q_pos d Y
  have hN : 2 * C.Q Y ≤ C.scale Y := by
    simpa only [h.Q_eq, scale_eq_optimized C h] using hAP
  have hD : 0 < C.D Y := by rw [h.D_eq]; exact D_pos d Y
  have hell : 0 < ell d Y := by
    have he := (d.activeScale_pos (Y : ℝ)).trans_le (lambda_le_ell d Y)
    exact_mod_cast he
  have hL : 0 < C.L Y := by simpa only [h.L_eq] using hell
  have hv' : (vbar d Y : ℝ) < C.mean Y := by rw [mean_eq_optimized C h]; exact hv
  have hH' : 0 < poissonCellHeight (C.mean Y) := by
    simpa only [mean_eq_optimized C h, cellH] using hH
  have hrho : roughDensity (C.D Y) = varrho d Y := by
    rw [h.D_eq, roughDensity_eq_varrho]
  have hreserve : coverageReserve angle (roughDensity (C.D Y))
      (poissonCellHeight (C.mean Y)) = reserveThreshold d angle Y := by
    rw [mean_eq_optimized C h, hrho]
    rfl
  have hμC : 144 ≤ C.mean Y := by rw [mean_eq_optimized C h]; exact hμ
  have hcover := ModelData.actual_cell_coverage_mean_at C Y hμC
  have hcell (r : C.Dilation Y) (c : ↥(C.actualCellNumbers Y angle)) :
      let H := cellH d Y
      let Kcell := cellWindowLength angle (mu d Y) (vbar d Y) H c
      let I : ℝ := ((H / (k + L0 d K Y) : ℕ) : ℝ)
      let m : ℝ := (Kcell : ℝ) * varrho d Y
      let τ := reserveThreshold d angle Y
      I * (1 - 7 / m - exp (-(m / 2 * L0 d K Y * centralPoissonConstant / (H : ℝ))) -
        8 / (m * centralPoissonConstant)) -
          (1 + I / τ) * m * memberOutBound d 30 K Y ≤
        uniformMean (fun s : Fin (C.Q Y) =>
          ∑' z : ℕ × C.Source Y, C.coupling Y s.val z *
            (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) angle
              (vbar d Y) (L0 d K Y) k τ z.2 (r, c) : ℝ)) := by
    have hLJ : C.L Y ≤ C.J Y := by rw [h.L_eq, h.J_eq]; exact Nat.le_add_right _ _
    have hr : 0 < (r : ℕ) := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp r.property).1
    have hdiv : (r : ℕ) * roughPeriod (C.D Y) ∣ C.Q Y := by
      rw [h.Q_eq, Q, ← h.D_eq]
      exact dilation_mul_roughPeriod_dvd_modulus hr (mem_Ioc.mp r.property).2
    have hKpos : 0 < cellWindowLength angle (C.mean Y) (vbar d Y)
        (poissonCellHeight (C.mean Y)) c := by
      rw [mean_eq_optimized C h]
      have hp : (0 : ℝ) < cellWindowLength angle (mu d Y) (vbar d Y) (cellH d Y) c :=
        (div_pos (Nat.cast_pos.mpr hH) (by positivity)).trans_le (hK (vbar d Y) c).1
      exact_mod_cast hp
    have hreserveBound : 4 * reserveThreshold d angle Y ≤
        ((cellWindowLength angle (C.mean Y) (vbar d Y)
          (poissonCellHeight (C.mean Y)) c : ℝ) * roughDensity (C.D Y) / 2) *
            centralPoissonConstant := by
      rw [mean_eq_optimized C h, hrho]
      apply reserveThreshold_mean_bound ha (varrho_pos d Y).le
        (Nat.cast_nonneg _) (hK (vbar d Y) c).1
      apply le_of_eq
      dsimp only [cellH]
      ring
    have hh := hcover angle (vbar d Y) (L0 d K Y) k r c
      (reserveThreshold d angle Y) (memberOutBound d 30 K Y)
      hQ hN ha (vbar_nonneg d Y) hv' hH' hLJ hdiv hKpos
      (reserveThreshold_pos d ha hH) (memberOutBound_nonneg d (by norm_num : (0 : ℝ) ≤ 30) K Y)
      hreserveBound (fun s hs j hj => hmask s hs r j (mem_filter.mp hj).2)
    simpa only [mean_eq_optimized C h, hrho, cellH] using hh
  have hh := actualMeanPivotCount_lower_from_cells C Y (vbar d Y) (L0 d K Y) k ha
    (vbar_nonneg d Y) hv' hH' hD hL hQ hN (memberOutBound_nonneg d (by norm_num : (0 : ℝ) ≤ 30) K Y)
    (fun c => by simpa only [mean_eq_optimized C h, cellH] using (hK (vbar d Y) c).1)
    (fun r c => by
      simpa only [mean_eq_optimized C h, hrho, cellH, coverageReserve, reserveThreshold,
        LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellMean] using hcell r c)
  simpa only [hreserve] using hh

/-- `thm:rate`, Q5: finite selected coverage deficit with the literal
constant `30` in every mask term.
-/
theorem selectedData_coverageDeficit_le_explicit_at (d : MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (theta : ℕ → ℝ) (K : ℝ) (k : ℕ → ℕ)
    {angle : ℝ} (ha : angle = log B / log a) (Y : ℕ)
    (hμ : 144 ≤ mu d Y) (hHangle : 2 * angle ≤ (cellH d Y : ℝ))
    (hAP : 2 * Q d Y ≤ N d Y) (hv : (vbar d Y : ℝ) < mu d Y)
    (hL0 : 0 < L0 d K Y)
    (hgain : 0 ≤ selectedGainRatio d theta K k Y ∧ selectedGainRatio d theta K k Y ≤ 2)
    (hmask : ∀ s ∈ range (Q d Y), ∀ r : (neutralData d B theta).Dilation Y,
      ∀ j : ↥(Ioc 0 (J d B Y)), RoughAt (D d Y) (ceilIndex (r : ℕ) s + (j : ℕ)) →
        weightedEventMass ((neutralData d B theta).coupling Y s)
          {z | ¬(neutralData d B theta).PaperMember Y s
            ((neutralData d B theta).remainder Y s z.1) (vbar d Y) (L0 d K Y) r j} ≤
              memberOutBound d 30 K Y) :
    (selectedData d B theta angle (vbar d) (L0 d K) k (reserveThreshold d angle)).coverageDeficit B Y ≤
      |1 - selectedGainRatio d theta K k Y| + 2 * coverageLoss d 30 K angle k Y / angle := by
  have hla : 0 < log (a : ℝ) := log_pos (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega))
  have hlB : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (show 1 < B by omega))
  have hangle : 0 < angle := by rw [ha]; exact div_pos hlB hla
  let C := neutralData d B theta
  have h := neutralData_parameters d B theta
  have hc := actual_global_coverage_at C h hangle Y K hμ hHangle hAP hv hmask (k Y)
  have hH : 0 < cellH d Y := poissonCellHeight_pos_of_large (by linarith : 36 ≤ mu d Y)
  have hell : 0 < ell d Y := by
    have he := (d.activeScale_pos (Y : ℝ)).trans_le (lambda_le_ell d Y)
    exact_mod_cast he
  have hstep : 0 < k Y + L0 d K Y := by omega
  have hf := coverageCountLower_ge_explicit C Y (L0 d K Y) (k Y) (memberOutBound d 30 K Y)
    hangle.le (mu_nonneg d Y) hell hH hstep
  have hrho : roughDensity (C.D Y) = varrho d Y := roughDensity_eq_varrho d Y
  have he : coverageNumericalLoss C Y angle (L0 d K Y) (k Y) (memberOutBound d 30 K Y) =
      coverageLoss d 30 K angle k Y := by
    simp only [coverageNumericalLoss, coverageLoss, hrho]
    rfl
  rw [he] at hf
  have hcount := hf.trans hc
  have hloss := coverageLoss_nonneg d (by norm_num : (0 : ℝ) ≤ 30) hangle K k Y
  have hG := div_nonneg hgain.1 hangle.le
  have hm := mul_le_mul_of_nonneg_right hcount hG
  have hscore := selectedData_score_normalization d hB theta K k ha Y hstep
  change (angle - coverageLoss d 30 K angle k Y) *
      (selectedGainRatio d theta K k Y / angle) ≤
      ((neutralData d B theta).actualMeanPivotCount Y angle (vbar d Y) (L0 d K Y) (k Y)
        (reserveThreshold d angle Y) * (k Y + L0 d K Y : ℕ) /
          ((Fintype.card ((neutralData d B theta).Dilation Y) : ℝ) * ell d Y)) *
            (selectedGainRatio d theta K k Y / angle) at hm
  rw [← hscore] at hm
  have hmul := mul_le_mul_of_nonneg_right hgain.2 (div_nonneg hloss hangle.le)
  have hratio : (angle - coverageLoss d 30 K angle k Y) *
      (selectedGainRatio d theta K k Y / angle) =
        selectedGainRatio d theta K k Y -
          selectedGainRatio d theta K k Y * (coverageLoss d 30 K angle k Y / angle) := by
    field_simp
  rw [hratio] at hm
  apply max_le
  · positivity
  · have habs := le_abs_self (1 - selectedGainRatio d theta K k Y)
    rw [mul_div_assoc]
    linarith

#print axioms cellWindowLength_comparable_at
#print axioms actual_global_coverage_at
#print axioms selectedData_coverageDeficit_le_explicit_at
end LambertDigits.Rates.Effective
