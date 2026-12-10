import LambertDigits.Rates.Effective.CoverageMembers
import LambertDigits.Rates.Effective.CoverageArithmetic

/-! # Explicit finite coverage rate for the actual source

`thm:rate`. The coefficient and logarithmic
mass threshold are literal terms; no asymptotic witness is selected.
-/
noncomputable section
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Effective
variable {a : ℕ}

theorem inv_rho_cellH_le_power_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ)
    (hr : 1 / (3 * (nu d Y)^dilationExponent) ≤ varrho d Y)
    (hH : (nu d Y)^(3:ℝ) ≤ (cellH d Y : ℝ)) (hν : 1 ≤ nu d Y) :
    1/(varrho d Y*(cellH d Y : ℝ)) ≤ 3*(nu d Y)^(-2:ℝ) := by
  have hn := activeNu_pos d (Y : ℝ)
  have hpow : (nu d Y)^dilationExponent ≤ nu d Y := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hν dilationExponent_bounds.2.le
  have hlo : 1/(3*nu d Y) ≤ varrho d Y :=
    (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤3))).trans hr
  have hHp : (0:ℝ)<cellH d Y := (rpow_pos_of_pos hn 3).trans_le hH
  have hprod := mul_le_mul hlo hH (rpow_nonneg hn.le 3) (varrho_pos d Y).le
  have hprod' : (nu d Y)^2/3 ≤ varrho d Y*(cellH d Y : ℝ) := by
    apply le_trans _ hprod
    apply le_of_eq
    norm_num only [rpow_ofNat]
    field_simp [hn.ne']
    <;> ring
  have hi := one_div_le_one_div_of_le (by positivity : 0<(nu d Y)^2/3) hprod'
  calc
    _ ≤ 1/((nu d Y)^2/3) := hi
    _ = 3*(nu d Y)^(-2:ℝ) := by rw [rpow_neg hn.le,rpow_two]; ring

theorem step_div_cellH_le_power_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K κ Cstep : ℝ} (hC : 0 ≤ Cstep)
    (Y : ℕ) (hs : (blockStep d K κ Y : ℝ) ≤ Cstep*nu d Y)
    (hH : (nu d Y)^(3:ℝ) ≤ (cellH d Y : ℝ)) :
    (blockStep d K κ Y : ℝ)/(cellH d Y : ℝ) ≤
      Cstep*(nu d Y)^(-2:ℝ) := by
  have hn := activeNu_pos d (Y : ℝ)
  have hHp := (rpow_pos_of_pos hn 3).trans_le hH
  calc
    _ ≤ (Cstep*nu d Y)/(cellH d Y : ℝ) := div_le_div_of_nonneg_right hs hHp.le
    _ ≤ (Cstep*nu d Y)/(nu d Y)^3 := by
      apply div_le_div_of_nonneg_left (mul_nonneg hC hn.le) (pow_pos hn 3)
      simpa only [rpow_ofNat] using hH
    _ = Cstep*(nu d Y)^(-2:ℝ) := by
      rw [rpow_neg hn.le,rpow_two]
      field_simp [hn.ne']
      <;> ring

theorem cell_boundary_le_power_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ)
    (hm : mu d Y ≤ lambda d Y) (hpower : (nu d Y)^(2:ℝ) ≤ lambda d Y) :
    (2*mu d Y+5*(cellH d Y : ℝ))/(ell d Y : ℝ) ≤
      14*(nu d Y)^(-2:ℝ) := by
  have hlam := d.activeScale_pos (Y : ℝ)
  have hlam2 := d.activeScale_ge_two (Y : ℝ)
  change 2 ≤ lambda d Y at hlam2
  have hh : (cellH d Y : ℝ)≤lambda d Y := by
    have hs := (poissonCellHeight_sq_le (mu_nonneg d Y)).trans hm
    change (cellH d Y : ℝ)^2≤lambda d Y at hs
    nlinarith [sq_nonneg ((cellH d Y : ℝ)-1)]
  have hell : (0:ℝ)<ell d Y := hlam.trans_le (lambda_le_ell d Y)
  have hf := Nat.lt_floor_add_one (lambda d Y^2)
  change lambda d Y^2 < (ell d Y : ℝ)+1 at hf
  have hden : lambda d Y^2 ≤ 2*(ell d Y : ℝ) := by nlinarith [lambda_le_ell d Y]
  have hb : (2*mu d Y+5*(cellH d Y : ℝ))/(ell d Y : ℝ) ≤ 14/lambda d Y := by
    apply (div_le_div_iff₀ hell hlam).mpr
    have hnum : 2*mu d Y+5*(cellH d Y : ℝ)≤7*lambda d Y := by linarith [hm]
    nlinarith [mul_le_mul_of_nonneg_right hnum hlam.le]
  have hn := activeNu_pos d (Y : ℝ)
  have hi := one_div_le_one_div_of_le (rpow_pos_of_pos hn 2) hpower
  have hp : 1/lambda d Y ≤ (nu d Y)^(-2:ℝ) := by
    simpa only [one_div, rpow_neg hn.le] using hi
  exact hb.trans (by simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤14))

theorem coverageModelLoss_le_power_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K angle : ℝ} (hK : 0 ≤ K) (ha : 0 < angle)
    (hlarge : 6 ≤ (centralPoissonConstant/(4*angle))*K) (Y : ℕ)
    (hν : 1 ≤ nu d Y) (hr : 1 / (3 * (nu d Y)^dilationExponent) ≤ varrho d Y)
    (hH : (nu d Y)^(3:ℝ) ≤ (cellH d Y : ℝ)) :
   
      coverageModelLoss angle (varrho d Y) (cellH d Y) (L0 d K Y) ≤
        (42*angle+1+48*angle/centralPoissonConstant)*(nu d Y)^(-2:ℝ) := by
  have hc := centralPoissonConstant_pos
  have hi := inv_rho_cellH_le_power_at d Y hr hH hν
  have he := no_hit_le_inv_sq_at d hK (div_pos hc (by positivity)) hlarge Y hν hr
  have h1 := mul_le_mul_of_nonneg_left hi (show 0≤14*angle by positivity)
  have h2 := mul_le_mul_of_nonneg_left hi (show 0≤16*angle/centralPoissonConstant by positivity)
  unfold coverageModelLoss
  have hid : 16*angle/(varrho d Y*(cellH d Y : ℝ)*centralPoissonConstant) =
      (16*angle/centralPoissonConstant)*(1/(varrho d Y*(cellH d Y : ℝ))) := by ring
  rw [hid]
  have hid1 : 14*angle/(varrho d Y*(cellH d Y : ℝ)) =
      (14*angle)*(1/(varrho d Y*(cellH d Y : ℝ))) := by ring
  rw [hid1]
  calc
    _ ≤ 14*angle*(3*(nu d Y)^(-2:ℝ))+(nu d Y)^(-2:ℝ)+
        (16*angle/centralPoissonConstant)*(3*(nu d Y)^(-2:ℝ)) :=
      add_le_add (add_le_add h1 he) h2
    _ = _ := by ring

/-- The literal coefficient of the entire selection loss, with mask constant `30`. -/
def coverageLossConstant (a : ℕ) (K κ angle : ℝ) : ℝ :=
  14 + angle * coverageStepConstant a K κ +
    angle * (42 * angle + 1 + 48 * angle / centralPoissonConstant) +
      2 * membershipConstant 30 K * coverageStepConstant a K κ +
        membershipConstant 30 K / paperReserveConstant angle

/-- The literal coefficient of the true normalized coverage deficit. -/
def explicitCoverageConstant (a B : ℕ) (K κ : ℝ) : ℝ :=
  gainErrorConstant a K κ
      (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))) +
    2 * coverageLossConstant a K κ (logRatio a B) / logRatio a B

/-- The finite numerical coverage budget at every larger logarithmic mass. -/
theorem coverageLoss_le_budget_at (d : MStarDataDiv a)
    {K κ C angle : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hC : 0 < C) (ha : 0 < angle)
    (hlarge : 6 ≤ (centralPoissonConstant / (4 * angle)) * K) (Y : ℕ)
    (hν : coverageNuThreshold a K κ C ≤ nu d Y)
    (hμhi : mu d Y ≤ lambda d Y)
    (hHlo : sqrt (lambda d Y) / 3 ≤ (cellH d Y : ℝ))
    (hHhi : (cellH d Y : ℝ) ≤ sqrt (lambda d Y)) :
    coverageLoss d 30 K angle (atomK d K κ) Y ≤
      coverageLossConstant a K κ angle * budgetWeight (nu d Y) := by
  have hgeom : coverageGeometryNuThreshold ≤ nu d Y := (le_max_left _ _).trans hν
  obtain ⟨_, _, _, hH, hlambda⟩ := coverage_geometry_at d Y hgeom hHlo hHhi
  have hH' : (nu d Y)^(3:ℝ) ≤ (cellH d Y : ℝ) := by simpa only [rpow_ofNat] using hH
  have hlambda' : (nu d Y)^(2:ℝ) ≤ lambda d Y := by simpa only [rpow_ofNat] using hlambda
  have hνe : exp 1 ≤ nu d Y := (le_max_left _ _).trans hgeom
  have hν1 : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hνe
  have hrough : coverageRoughnessNuThreshold ≤ nu d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  obtain ⟨hρlo, hρhi, hD, _⟩ := coverage_roughness_at d Y hν1 hrough
  have hstep := (coverage_gain_of_nu d hK.le hκ hC Y hν hHlo hHhi).2.1
  have hloga : 0 < log a := log_pos (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega))
  have hstepC : 0 ≤ coverageStepConstant a K κ := by unfold coverageStepConstant; positivity
  have hcell := cell_boundary_le_power_at d Y hμhi hlambda'
  have hstepY := step_div_cellH_le_power_at d hstepC Y hstep hH'
  have hmodel := coverageModelLoss_le_power_at d hK.le ha hlarge Y hν1 hρlo hH'
  have hmask := memberOutBound_rho_step_le_budget_at d (by norm_num : (0 : ℝ) ≤ 30)
    hK hstepC Y hνe hD hρhi hstep
  have hmember := memberOutBound_le_budget_at d (by norm_num : (0 : ℝ) ≤ 30) hK Y hνe hD
  have hexp : (-2 : ℝ) ≤ -budgetExponent := by
    rw [budgetExponent_eq_one_sub]
    linarith [dilationExponent_pos]
  have hpow := rpow_le_budgetWeight_at hexp hνe
  have hres := paperReserveConstant_pos ha
  have hcentral := centralPoissonConstant_pos
  have hCp : 0 ≤ 42 * angle + 1 + 48 * angle / centralPoissonConstant := by positivity
  have hcB := hcell.trans (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 14))
  have hsB := hstepY.trans (mul_le_mul_of_nonneg_left hpow hstepC)
  have hmB := hmodel.trans (mul_le_mul_of_nonneg_left hpow hCp)
  have hmask2 := div_le_div_of_nonneg_right hmember hres.le
  have hs := mul_le_mul_of_nonneg_left hsB ha.le
  have hm := mul_le_mul_of_nonneg_left hmB ha.le
  unfold coverageLoss coverageMaskLoss coverageLossConstant
  change (2 * mu d Y + 5 * (cellH d Y : ℝ)) / (ell d Y : ℝ) +
    angle * (blockStep d K κ Y : ℝ) / (cellH d Y : ℝ) +
    angle * coverageModelLoss angle (varrho d Y) (cellH d Y) (L0 d K Y) +
    (memberOutBound d 30 K Y * varrho d Y * (blockStep d K κ Y : ℝ) +
      memberOutBound d 30 K Y / paperReserveConstant angle) ≤ _
  rw [mul_div_assoc]
  have hsummed := add_le_add (add_le_add (add_le_add hcB hs) hm) (add_le_add hmask hmask2)
  convert hsummed using 1 <;> ring

/-- Positivity of the literal normalized coverage constant. -/
theorem explicitCoverageConstant_pos (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B)
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) : 0 < explicitCoverageConstant a B K κ := by
  have ha := logRatio_pos d.two_le_a hB
  have hloga : 0 < log a := log_pos (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega))
  have hgain := gainErrorConstant_pos d (C := paperAtomConstant (logRatio a B) κ
    (paperReserveConstant (logRatio a B))) hK.le hκ
  have hc := centralPoissonConstant_pos
  have hres := paperReserveConstant_pos ha
  have hm := membershipConstant_pos (K := K) (by norm_num : (0 : ℝ) ≤ 30)
  unfold explicitCoverageConstant coverageLossConstant coverageStepConstant
  positivity

/-- `thm:rate`, Q5: actual normalized coverage at the explicit rate.
The remaining hypotheses are finite arithmetic geometry and the actual
mask estimate, never witnesses extracted from eventual statements.
-/
theorem optimizedData_coverage_rate_at (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B)
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hlarge : 6 ≤ (centralPoissonConstant / (4 * logRatio a B)) * K) (Y : ℕ)
    (hν : coverageNuThreshold a K κ
      (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))) ≤ nu d Y)
    (hμ : 144 ≤ mu d Y) (hμhi : mu d Y ≤ lambda d Y)
    (hHlo : sqrt (lambda d Y) / 3 ≤ (cellH d Y : ℝ))
    (hHhi : (cellH d Y : ℝ) ≤ sqrt (lambda d Y))
    (hHangle : 2 * logRatio a B ≤ (cellH d Y : ℝ))
    (hAP : 2 * Q d Y ≤ N d Y) (hv : (vbar d Y : ℝ) < mu d Y)
    (hmask : ∀ s ∈ Finset.range (Q d Y),
      ∀ r : (neutralData d B (atomTheta d κ
        (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))).Dilation Y,
      ∀ j : ↥(Finset.Ioc 0 (J d B Y)), RoughAt (D d Y) (ceilIndex (r : ℕ) s + (j : ℕ)) →
        weightedEventMass ((neutralData d B (atomTheta d κ
          (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))).coupling Y s)
          {z | ¬(neutralData d B (atomTheta d κ
            (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))).PaperMember Y s
            ((neutralData d B (atomTheta d κ
              (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))).remainder Y s z.1)
              (vbar d Y) (L0 d K Y) r j} ≤ memberOutBound d 30 K Y) :
    (optimizedData d B K κ).coverageDeficit B Y ≤
      explicitCoverageConstant a B K κ * budgetWeight (nu d Y) := by
  let angle := logRatio a B
  let Cθ := paperAtomConstant angle κ (paperReserveConstant angle)
  let θ := atomTheta d κ Cθ
  have ha : 0 < angle := logRatio_pos d.two_le_a hB
  have hCθ : 0 < Cθ := paperAtomConstant_pos ha (paperReserveConstant_pos ha)
  obtain ⟨hgain, _, hgain2, _⟩ := coverage_gain_of_nu d hK.le hκ hCθ Y hν hHlo hHhi
  have hgeom : coverageGeometryNuThreshold ≤ nu d Y := (le_max_left _ _).trans hν
  have hνe : exp 1 ≤ nu d Y := (le_max_left _ _).trans hgeom
  have hlogν : 1 ≤ log (nu d Y) := by simpa only [log_exp] using log_le_log (exp_pos (1 : ℝ)) hνe
  have hL0 : 0 < L0 d K Y := by
    apply Nat.ceil_pos.mpr
    have hn := activeNu_pos d (Y : ℝ)
    exact mul_pos (mul_pos hK (rpow_pos_of_pos hn _)) (by linarith)
  have hcov := selectedData_coverageDeficit_le_explicit_at d hB θ K (atomK d K κ)
    (angle := angle) rfl Y hμ hHangle hAP hv hL0 hgain2 hmask
  have hr := coverageLoss_le_budget_at d hK hκ hCθ ha hlarge Y hν hμhi hHlo hHhi
  change (optimizedData d B K κ).coverageDeficit B Y ≤
    |1 - selectedGainRatio d θ K (atomK d K κ) Y| +
      2 * coverageLoss d 30 K angle (atomK d K κ) Y / angle at hcov
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)) ha.le
  have hsum := hcov.trans (add_le_add hgain hh)
  unfold explicitCoverageConstant
  convert hsum using 1 <;> ring

#print axioms inv_rho_cellH_le_power_at
#print axioms step_div_cellH_le_power_at
#print axioms cell_boundary_le_power_at
#print axioms coverageModelLoss_le_power_at
#print axioms coverageLoss_le_budget_at
#print axioms explicitCoverageConstant_pos
#print axioms optimizedData_coverage_rate_at
end LambertDigits.Rates.Effective
