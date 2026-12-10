import LambertDigits.Rates.MembershipRate
import LambertDigits.Rates.ArithmeticCoverageBudget
import LambertDigits.Rates.GainQuantitative
import LambertDigits.Rates.BasicRates

/-! # The entire literal coverage loss at the optimized rate -/
noncomputable section
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Topology
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

theorem inv_rho_cellH_le_power_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, 1/(varrho d Y*(cellH d Y : ℝ)) ≤ 3*(nu d Y)^(-2:ℝ) := by
  filter_upwards [varrho_bounds_eventually d,nu_rpow_le_cellH_eventually d 3,
    (nu_tendsto d).eventually_ge_atTop 1] with Y hr hH hν
  have hn := activeNu_pos d (Y : ℝ)
  have hpow : (nu d Y)^dilationExponent ≤ nu d Y := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hν dilationExponent_bounds.2.le
  have hlo : 1/(3*nu d Y) ≤ varrho d Y :=
    (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤3))).trans hr.1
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

theorem step_div_cellH_le_power_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K κ Cstep : ℝ} (hC : 0 ≤ Cstep)
    (hstep : ∀ᶠ Y in atTop, (blockStep d K κ Y : ℝ) ≤ Cstep*nu d Y) :
    ∀ᶠ Y in atTop, (blockStep d K κ Y : ℝ)/(cellH d Y : ℝ) ≤
      Cstep*(nu d Y)^(-2:ℝ) := by
  filter_upwards [hstep,nu_rpow_le_cellH_eventually d 3] with Y hs hH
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

theorem cell_boundary_le_power_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, (2*mu d Y+5*(cellH d Y : ℝ))/(ell d Y : ℝ) ≤
      14*(nu d Y)^(-2:ℝ) := by
  filter_upwards [mu_bounds_eventually d,nu_rpow_le_lambda_eventually d 2] with Y hm hpower
  have hlam := d.activeScale_pos (Y : ℝ)
  have hlam2 := d.activeScale_ge_two (Y : ℝ)
  have hh : (cellH d Y : ℝ)≤lambda d Y := by
    have hs := (poissonCellHeight_sq_le (mu_nonneg d Y)).trans hm.2
    change (cellH d Y : ℝ)^2≤lambda d Y at hs
    nlinarith [sq_nonneg ((cellH d Y : ℝ)-1)]
  have hell : (0:ℝ)<ell d Y := hlam.trans_le (lambda_le_ell d Y)
  have hf := Nat.lt_floor_add_one (lambda d Y^2)
  change lambda d Y^2 < (ell d Y : ℝ)+1 at hf
  have hden : lambda d Y^2 ≤ 2*(ell d Y : ℝ) := by nlinarith
  have hb : (2*mu d Y+5*(cellH d Y : ℝ))/(ell d Y : ℝ) ≤ 14/lambda d Y := by
    apply (div_le_div_iff₀ hell hlam).mpr
    have hnum : 2*mu d Y+5*(cellH d Y : ℝ)≤7*lambda d Y := by linarith [hm.2]
    nlinarith [mul_le_mul_of_nonneg_right hnum hlam.le]
  have hn := activeNu_pos d (Y : ℝ)
  have hi := one_div_le_one_div_of_le (rpow_pos_of_pos hn 2) hpower
  have hp : 1/lambda d Y ≤ (nu d Y)^(-2:ℝ) := by
    simpa only [one_div, rpow_neg hn.le] using hi
  exact hb.trans (by simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤14))

/-- The enlarged bottom band makes all three numerical Poisson terms
smaller than a quadratic inverse power of `nu`. -/
theorem coverageModelLoss_le_power_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K angle : ℝ} (hK : 0 ≤ K) (ha : 0 < angle)
    (hlarge : 6 ≤ (centralPoissonConstant/(4*angle))*K) :
    ∀ᶠ Y in atTop,
      coverageModelLoss angle (varrho d Y) (cellH d Y) (L0 d K Y) ≤
        (42*angle+1+48*angle/centralPoissonConstant)*(nu d Y)^(-2:ℝ) := by
  have hc := centralPoissonConstant_pos
  filter_upwards [inv_rho_cellH_le_power_eventually d,
    no_hit_le_inv_sq_eventually d hK (div_pos hc (by positivity)) hlarge] with Y hi he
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

/-- Every actual coverage loss fits the optimized
budget; the constant depends only on the fixed arithmetic datum and base. -/
theorem coverageLoss_le_budget_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {A K angle κ Cstep : ℝ} (hA : 0 ≤ A) (hK : 0 < K) (ha : 0 < angle)
    (hlarge : 6 ≤ (centralPoissonConstant/(4*angle))*K) (hCstep : 0 ≤ Cstep)
    (hstep : ∀ᶠ Y in atTop, (blockStep d K κ Y : ℝ) ≤ Cstep*nu d Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y in atTop,
      coverageLoss d A K angle (atomK d K κ) Y ≤ C*budgetWeight (nu d Y) := by
  let Cm := membershipConstant A K
  let Cp := 42*angle+1+48*angle/centralPoissonConstant
  let C := 14+angle*Cstep+angle*Cp+2*Cm*Cstep+Cm/paperReserveConstant angle
  have hCm : 0<Cm := membershipConstant_pos hA
  have hres := paperReserveConstant_pos ha
  have hcentral := centralPoissonConstant_pos
  have hCp : 0<Cp := by dsimp only [Cp]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  have hexp : (-2:ℝ)≤-budgetExponent := by
    rw [budgetExponent_eq_one_sub]
    linarith [dilationExponent_pos]
  filter_upwards [cell_boundary_le_power_eventually d,
    step_div_cellH_le_power_eventually d hCstep hstep,
    coverageModelLoss_le_power_eventually d hK.le ha hlarge,
    memberOutBound_rho_step_le_budget d hA hK hCstep hstep,
    memberOutBound_le_budget_eventually d hA hK,
    (nu_tendsto d).eventually (rpow_le_budgetWeight_eventually hexp)]
    with Y hcell hstepY hmodel hmask hmember hpow
  have hcB := hcell.trans (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤14))
  have hsB := hstepY.trans (mul_le_mul_of_nonneg_left hpow hCstep)
  have hmB := hmodel.trans (mul_le_mul_of_nonneg_left hpow hCp.le)
  have hmask2 := div_le_div_of_nonneg_right hmember hres.le
  have hs := mul_le_mul_of_nonneg_left hsB ha.le
  have hm := mul_le_mul_of_nonneg_left hmB ha.le
  unfold coverageLoss coverageMaskLoss
  change (2*mu d Y+5*(cellH d Y : ℝ))/(ell d Y : ℝ)+
    angle*(blockStep d K κ Y : ℝ)/(cellH d Y : ℝ)+
    angle*coverageModelLoss angle (varrho d Y) (cellH d Y) (L0 d K Y)+
    (memberOutBound d A K Y*varrho d Y*(blockStep d K κ Y : ℝ)+
      memberOutBound d A K Y/paperReserveConstant angle) ≤ _
  dsimp only [C,Cm,Cp] at *
  rw [mul_div_assoc]
  have hsummed := add_le_add (add_le_add (add_le_add hcB hs) hm) (add_le_add hmask hmask2)
  convert hsummed using 1 <;> ring

#print axioms coverageLoss_le_budget_eventually
end LambertDigits.Rates.Arithmetic
