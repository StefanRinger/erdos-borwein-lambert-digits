import LambertDigits.Rates.CellParameters
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowLengths
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReserveParameter
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughnessCRT

/-! Literal optimized cell windows and their common reserve. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Rates.Arithmetic

/-- Actual integer cell-window geometry at the optimized cutoff. -/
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

/-- Actual integer cell-window geometry at the optimized cutoff. -/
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

theorem roughDensity_eq_varrho {a : ℕ} (d : MStarDataDiv a) (Y : ℕ) :
    roughDensity (D d Y) = varrho d Y := by rw [roughDensity_eq]; rfl

theorem varrho_pos {a : ℕ} (d : MStarDataDiv a) (Y : ℕ) : 0 < varrho d Y := by
  exact PrimeGapNormality.Prime.eulerProdNat_pos (D d Y)

theorem reserveThreshold_pos {a : ℕ} (d : MStarDataDiv a) {angle : ℝ}
    (hangle : 0 < angle) {Y : ℕ} (hH : 0 < cellH d Y) :
    0 < reserveThreshold d angle Y :=
  mul_pos (mul_pos (paperReserveConstant_pos hangle) (varrho_pos d Y))
    (Nat.cast_pos.mpr hH)

end LambertDigits.Rates.Arithmetic

#print axioms LambertDigits.Rates.Arithmetic.cellWindowLength_comparable_eventually
