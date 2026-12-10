import LambertDigits.Pisot.Rates.SignedCoverage
import LambertDigits.Rates.Effective.CoverageSmallErrors
import LambertDigits.Rates.Pisot.Arithmetic.GainPenalty

/-! Explicit cost of the actual change of signed couplings. -/
noncomputable section
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence (MStarDataDiv)
open LambertDigits.Normality.Divergence.Pisot (multiplicativeAngle multiplicative_angle_pos)
open LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic LambertDigits.Rates.Effective
open scoped Classical Topology
namespace LambertDigits.Pisot.Rates
variable {a : ℕ}

/-- `thm:rate-pisot`: the displayed two-coupling loss constant.
-/
def signedPenaltyConstant (a : ℕ) (β κ : ℝ) : ℝ :=
  32*(1/(2*κ)+|log (paperAtomConstant (multiplicativeAngle a β) κ
    (paperReserveConstant (multiplicativeAngle a β)))|)/log β

/-- `thm:rate-pisot`: the actual two-coupling loss at the displayed mass threshold.
-/
theorem signed_coupling_penalty_of_mass (d : MStarDataDiv a) {padding bottom β κ : ℝ}
    (hβ : 1 < β) (hκ : 0 < κ) (Y : ℕ)
    (hmass0 : signedCoverageMassThreshold d padding bottom (multiplicativeAngle a β) κ ≤ lambda d Y) :
    32*log (1/multiplicativeTheta d padding bottom β κ Y)/(log β*lambda d Y^4) ≤
      signedPenaltyConstant a β κ*budgetWeight (nu d Y) := by
  let angle := multiplicativeAngle a β
  let Cθ := paperAtomConstant angle κ (paperReserveConstant angle)
  let C0 := 1/(2*κ)+|log Cθ|
  have ha := multiplicative_angle_pos d hβ
  have hc : 0 < Cθ := paperAtomConstant_pos ha (paperReserveConstant_pos ha)
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hβlog := log_pos hβ
  have hs : signedArithmeticMassThreshold d padding ≤ lambda d Y := (le_max_left _ _).trans hmass0
  have har := signed_arithmetic_old_tests d padding Y hs
  have hν := signed_coverage_nu d padding bottom angle κ Y hmass0
  have hgeom : coverageGeometryNuThreshold ≤ nu d Y := (le_max_left _ _).trans hν
  obtain ⟨hHp0,_,hH,_,_⟩ := coverage_geometry_at d Y hgeom
    (cell_height_bounds d 2 Y har).1 (cell_height_bounds d 2 Y har).2.1
  have hHp : 0 < cellH d Y := by omega
  have hmass : 1 ≤ lambda d Y := le_trans (by norm_num : (1:ℝ) ≤ 2) (d.activeScale_ge_two (Y:ℝ))
  have hbudget := inv_lambda_le_budget_at d Y (nu_ge_exp_one_of_mass d 2 Y har)
  have hmpos : 0 < lambda d Y := d.activeScale_pos (Y:ℝ)
  have hnu : nu d Y ≤ lambda d Y := by
    change log (lambda d Y) ≤ lambda d Y
    linarith [log_le_sub_one_of_pos hmpos]
  have hlog : log (1 / multiplicativeTheta d padding bottom β κ Y) ≤ C0*lambda d Y := by
    change log (1 / atomTheta d κ Cθ Y) ≤ _
    rw [log_inv_atomTheta_exact d κ hc hHp]
    have hh := div_le_div_of_nonneg_right hH (by positivity : 0≤2*κ)
    have hn := div_le_div_of_nonneg_right hnu (by positivity : 0≤2*κ)
    have hc' := le_abs_self (-log Cθ)
    rw [abs_neg] at hc'
    have hm := mul_le_mul_of_nonneg_left hmass (abs_nonneg (log Cθ))
    calc
      _ ≤ lambda d Y/(2*κ)+|log Cθ| := by linarith [log_inv_varrho_nonneg d Y]
      _ ≤ lambda d Y/(2*κ)+|log Cθ| * lambda d Y := by linarith
      _ = C0*lambda d Y := by dsimp only [C0]; ring
  have hpow : (lambda d Y)^2 ≤ (lambda d Y)^4 := by
    nlinarith [sq_nonneg ((lambda d Y)^2-1)]
  have hbound : log (1 / multiplicativeTheta d padding bottom β κ Y) /
      (lambda d Y)^4 ≤ C0/lambda d Y := by
    apply (div_le_div_of_nonneg_right hlog (by positivity)).trans
    apply (div_le_div_of_nonneg_left (mul_nonneg hC0.le hmpos.le) (pow_pos hmpos 2) hpow).trans_eq
    field_simp
    <;> ring
  have hh := mul_le_mul_of_nonneg_left hbound (show 0≤32/log β by positivity)
  have hb := mul_le_mul_of_nonneg_left hbudget (show 0≤32*C0/log β by positivity)
  calc
    _ = (32/log β)*(log (1/multiplicativeTheta d padding bottom β κ Y)/(lambda d Y)^4) := by ring
    _ ≤ (32/log β)*(C0/lambda d Y) := hh
    _ = (32*C0/log β)*(1/lambda d Y) := by ring
    _ ≤ _ := hb

/-- `thm:rate-pisot`: the actual signed forward read is short at the displayed mass.
-/
theorem signed_reading_length_le_four_ell (d : MStarDataDiv a) {padding : ℝ} (hp : 0 ≤ padding)
    (Y : ℕ) (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
    (multiplicativeLPrime d padding Y:ℝ) ≤ 4*(multiplicativeEll d padding Y:ℝ) := by
  have h := signed_padding_le_word_of_mass d hp Y hmass
  have hh : multiplicativeLPrime d padding Y ≤ 4*multiplicativeEll d padding Y := by
    dsimp only [multiplicativeLPrime]
    omega
  exact_mod_cast hh

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.signed_coupling_penalty_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_reading_length_le_four_ell
