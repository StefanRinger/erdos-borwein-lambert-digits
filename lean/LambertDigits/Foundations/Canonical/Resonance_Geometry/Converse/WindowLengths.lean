import LambertDigits.Resonance.Geometry.Converse.CellWindow
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomScales
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowScales
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.VarianceScales

/-! Uniform bounds for the actual integer cell-window lengths. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse

theorem cellWindowLength_bounds {angle : ℝ} (hangle : 0 < angle)
    (μ : ℝ) (vbar : ℤ) (H : ℕ) (k : ℤ) :
    (H : ℝ) / angle - 1 ≤ (cellWindowLength angle μ vbar H k : ℝ) ∧
      (cellWindowLength angle μ vbar H k : ℝ) ≤ (H : ℝ) / angle + 1 := by
  let u : ℝ := (μ + (vbar : ℝ) - gridCellLower H k) / angle
  let l : ℝ := (μ + (vbar : ℝ) - gridCellLower H k - H) / angle
  have hlu : l ≤ u := by
    apply div_le_div_of_nonneg_right _ hangle.le
    have hH : (0 : ℝ) ≤ H := by positivity
    linarith
  have hfloor : (0 : ℤ) ≤ ⌊u⌋ - ⌊l⌋ := sub_nonneg.mpr (Int.floor_mono hlu)
  have hlenZ : (cellWindowLength angle μ vbar H k : ℤ) = ⌊u⌋ - ⌊l⌋ :=
    Int.toNat_of_nonneg hfloor
  have hlen : (cellWindowLength angle μ vbar H k : ℝ) = (⌊u⌋ : ℝ) - (⌊l⌋ : ℝ) := by
    exact_mod_cast hlenZ
  have hdiff : u - l = (H : ℝ) / angle := by dsimp only [u,l]; ring
  have hul := Int.floor_le u
  have huh := Int.lt_floor_add_one u
  have hll := Int.floor_le l
  have hlh := Int.lt_floor_add_one l
  constructor <;> linarith

theorem cellWindowLength_le_mul_height {angle : ℝ} (hangle : 0 < angle)
    (μ : ℝ) (vbar : ℤ) {H : ℕ} (hH : 1 ≤ H) (k : ℤ) :
    (cellWindowLength angle μ vbar H k : ℝ) ≤ (1 / angle + 1) * H := by
  have hh := (cellWindowLength_bounds hangle μ vbar H k).2
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  calc
    _ ≤ (H : ℝ) / angle + 1 := hh
    _ ≤ (H : ℝ) / angle + H := add_le_add le_rfl hHr
    _ = _ := by ring

namespace ExponentialParameters

theorem cellWindowLength_comparable_eventually {a : ℕ} (d : MStarData a)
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

theorem vbar_lt_mu_eventually {a : ℕ} (d : MStarData a) :
    ∀ᶠ Y in atTop, (vbar d Y : ℝ) < mu d Y := by
  have hsmall := (LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto.comp
    tendsto_natCast_atTop_atTop).eventually_lt_const
      (show (0 : ℝ) < d.κ₀/24 from div_pos d.κ₀_pos (by norm_num))
  filter_upwards [hsmall, vbar_le_six_nu_eventually d, mu_bounds_eventually d,
    lambda_tendsto.eventually_gt_atTop 0] with Y hnu hv hm hlambda
  change nu Y/lambda Y < d.κ₀/24 at hnu
  have hn := (div_lt_iff₀ hlambda).mp hnu
  have hpos := mul_pos d.κ₀_pos hlambda
  nlinarith [hm.1]

theorem cellWindowLength_large_eventually {a : ℕ} (d : MStarData a)
    {angle : ℝ} (hangle : 0 < angle) (T : ℕ) :
    ∀ᶠ Y in atTop, ∀ vbar k : ℤ,
      T ≤ cellWindowLength angle (mu d Y) vbar (cellH d Y) k := by
  filter_upwards [(cellH_cast_tendsto d).eventually_ge_atTop (angle * ((T : ℝ) + 2))]
    with Y hY
  intro vbar k
  have hh := (cellWindowLength_bounds hangle (mu d Y) vbar (cellH d Y) k).1
  have hdiv : (T : ℝ) + 2 ≤ (cellH d Y : ℝ) / angle := (le_div_iff₀ hangle).mpr (by nlinarith)
  exact_mod_cast (show (T : ℝ) ≤ cellWindowLength angle (mu d Y) vbar (cellH d Y) k by linarith)

end ExponentialParameters

#print axioms cellWindowLength_bounds
#print axioms ExponentialParameters.cellWindowLength_large_eventually

end LambertDigits.Resonance.Geometry.Converse
