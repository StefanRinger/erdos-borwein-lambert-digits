import LambertDigits.Normality.Divergence.Exponential.GainScales
import LambertDigits.Normality.Divergence.Exponential.VarianceCenter
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowLengths
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReserveParameter

/-! True integer window lengths; generic floor identities and the universal
reserve constant are reused directly from the existing modules. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Exponential.ActiveParameters

/-- Paper: lem:cells (Lemma F.16), actual integer cell-window geometry. -/
theorem cellWindowLength_comparable_eventually {a : ℕ} (d : MStarDataDiv a)
    {angle : ℝ} (hangle : 0 < angle) :
    ∀ᶠ Y in atTop, ∀ vbar k : ℤ,
      (cellH d Y : ℝ)/(2*angle) ≤
          (cellWindowLength angle (mu d Y) vbar (cellH d Y) k : ℝ) ∧
        (cellWindowLength angle (mu d Y) vbar (cellH d Y) k : ℝ) ≤
          (1/angle+1)*(cellH d Y : ℝ) := by
  filter_upwards [(cellH_cast_tendsto d).eventually_ge_atTop (2*angle),
    (cellH_tendsto d).eventually_ge_atTop 1] with Y hH hHone
  intro vbar k
  have h := cellWindowLength_bounds hangle (mu d Y) vbar (cellH d Y) k
  have htwo : (2 : ℝ) ≤ (cellH d Y : ℝ)/angle :=
    (le_div_iff₀ hangle).mpr (by linarith)
  constructor
  · have he : (cellH d Y : ℝ)/(2*angle)=((cellH d Y : ℝ)/angle)/2 := by ring
    rw [he]
    linarith
  · exact cellWindowLength_le_mul_height hangle (mu d Y) vbar hHone k

/-- Paper: lem:cells (Lemma F.16), actual integer cell-window geometry. -/
theorem vbar_lt_mu_eventually {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y in atTop, (vbar d Y : ℝ) < mu d Y := by
  have hsmall := (nu_div_lambda_tendsto_zero d).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 24)
  filter_upwards [hsmall, vbar_le_six_nu_eventually d, mu_bounds_eventually d,
    (lambda_tendsto d).eventually_gt_atTop 0] with Y hnu hv hm hlambda
  change nu d Y/lambda d Y < (1 : ℝ)/24 at hnu
  have hn := (div_lt_iff₀ hlambda).mp hnu
  have hpos := hlambda
  nlinarith [hm.1]

/-- Paper: lem:cells (Lemma F.16), actual integer cell-window geometry. -/
theorem cellWindowLength_large_eventually {a : ℕ} (d : MStarDataDiv a)
    {angle : ℝ} (hangle : 0 < angle) (T : ℕ) :
    ∀ᶠ Y in atTop, ∀ vbar k : ℤ,
      T ≤ cellWindowLength angle (mu d Y) vbar (cellH d Y) k := by
  filter_upwards [(cellH_cast_tendsto d).eventually_ge_atTop (angle * ((T : ℝ) + 2))]
    with Y hY
  intro vbar k
  have hh := (cellWindowLength_bounds hangle (mu d Y) vbar (cellH d Y) k).1
  have hdiv : (T : ℝ) + 2 ≤ (cellH d Y : ℝ) / angle := (le_div_iff₀ hangle).mpr (by nlinarith)
  exact_mod_cast (show (T : ℝ) ≤ cellWindowLength angle (mu d Y) vbar (cellH d Y) k by linarith)

def reserveThreshold {a : ℕ} (d : MStarDataDiv a) (angle : ℝ) (Y : ℕ) : ℝ :=
  paperReserveConstant angle * varrho d Y * cellH d Y

/-- Paper: X:atom, the true positive retained-card reserve.
-/
theorem reserveThreshold_pos {a : ℕ} (d : MStarDataDiv a) {angle : ℝ}
    (hangle : 0 < angle) {Y : ℕ} (hH : 0 < cellH d Y) :
    0 < reserveThreshold d angle Y :=
  mul_pos (mul_pos (paperReserveConstant_pos hangle) (varrho_pos d Y))
    (Nat.cast_pos.mpr hH)

end LambertDigits.Normality.Divergence.Exponential.ActiveParameters
