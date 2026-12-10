import LambertDigits.Rates.Pisot.Arithmetic.PivotRecord
import LambertDigits.Rates.Pisot.Arithmetic.ScaleBounds
import LambertDigits.Rates.BasicRates
import LambertDigits.Normality.Divergence.Pisot.CouplingRates

/-! # Quantitative cost of changing the genuine optimized couplings -/
noncomputable section
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence (MStarDataDiv)
open LambertDigits.Normality.Divergence.Pisot (multiplicativeAngle multiplicative_angle_pos)
open LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ}

theorem eventually_readingLength_le_four_ell (d : MStarDataDiv a) (padding : ℝ)
    (hpadding : 0 ≤ padding) :
    ∀ᶠ Y in atTop, (multiplicativeLPrime d padding Y : ℝ) ≤
      4 * (multiplicativeEll d padding Y : ℝ) := by
  filter_upwards [(padding_div_wordLength_tendsto_zero d padding hpadding).eventually_le_const
      (by norm_num : (0:ℝ)<1),d.wordLengthNat_tendsto.eventually_gt_atTop 0]
    with Y hh hL
  have hdiv := (div_le_iff₀ (Nat.cast_pos.mpr hL)).mp hh
  simp only [one_mul] at hdiv
  simp only [multiplicativeLPrime,Nat.cast_add]
  linarith [(Nat.cast_nonneg (multiplicativeEll d padding Y) : (0:ℝ)≤_)]

/-- The actual two-coupling penalty is bounded by the optimized budget. -/
theorem coupling_gain_penalty_rate (d : MStarDataDiv a) (padding bottom : ℝ)
    {β κ : ℝ} (hβ : 1 < β) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y in atTop,
      32 * log (1 / multiplicativeTheta d padding bottom β κ Y) /
        (log β * multiplicativeLambda d padding Y ^ (4:ℕ)) ≤ C * budgetWeight (nu d Y) := by
  let angle := multiplicativeAngle a β
  let Cθ := paperAtomConstant angle κ (paperReserveConstant angle)
  let C0 := 1/(2*κ)+|log Cθ|
  have ha := multiplicative_angle_pos d hβ
  have hc : 0 < Cθ := paperAtomConstant_pos ha (paperReserveConstant_pos ha)
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hβlog := log_pos hβ
  refine ⟨32*C0/log β,by positivity,?_⟩
  filter_upwards [logCellH_upper_eventually d,(cellH_tendsto d).eventually_gt_atTop 0,
    (lambda_tendsto d).eventually_ge_atTop 1,inv_lambda_le_budget_eventually d]
    with Y hH hHp hmass hbudget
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

end LambertDigits.Rates.Pisot.Arithmetic
#print axioms LambertDigits.Rates.Pisot.Arithmetic.coupling_gain_penalty_rate
