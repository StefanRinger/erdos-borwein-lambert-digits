import LambertDigits.Rates.ArithmeticVarianceScales
import LambertDigits.Normality.Divergence.Exponential.BoundaryScales

/-! The genuine optimized repeated-prime boundary and its two-over-D bound. -/
namespace LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open APMoments
open scoped Classical Topology
noncomputable section
variable {a : ℕ} (d : MStarDataDiv a)

def repeatedBoundary (Y : ℕ) : ℝ :=
  4 * (Q d Y : ℝ) * (Nat.sqrt (3*N d Y) : ℝ) *
    (Nat.log 2 (3*N d Y) : ℝ) / N d Y

/-- The literal pair-counting boundary remains small after multiplication by the actual dilation. -/
theorem D_boundary_tendsto_zero :
    Tendsto (fun Y => (D d Y : ℝ)*repeatedBoundary d Y) atTop (𝓝 0) := by
  have hlim := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero.comp
    (N_tendsto d)).const_mul (16/log 2)
  simp only [mul_zero,Function.comp_def] at hlim
  apply squeeze_zero' (Eventually.of_forall fun Y => by unfold repeatedBoundary; positivity) _ hlim
  filter_upwards [Q_le_N_rpow_eventually d (ε := 1/8) (by norm_num),
    (N_tendsto d).eventually_ge_atTop 3] with Y hQ hN
  have hNnat : 3≤N d Y := by exact_mod_cast hN
  have hNpos : (0:ℝ)<N d Y := by linarith
  have hD : (D d Y:ℝ)≤Q d Y := by
    exact_mod_cast Nat.le_of_dvd (Q_pos d Y) (dvd_dilationCRTModulus (D_pos d Y) le_rfl)
  have hDQ : (D d Y:ℝ)*(Q d Y:ℝ)≤(N d Y:ℝ)^(1/4:ℝ) := by
    calc
      _ ≤ (Q d Y:ℝ)*(Q d Y:ℝ) := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)
      _ ≤ (N d Y:ℝ)^(1/8:ℝ)*(N d Y:ℝ)^(1/8:ℝ) := by gcongr
      _ = _ := by rw [← rpow_add hNpos]; congr 1; norm_num
  have hs := LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.boundary_sqrt_le (N d Y)
  have hl := LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.boundary_log_le hNnat
  have hpow : (N d Y:ℝ)^(1/4:ℝ)*(N d Y:ℝ)^(1/2:ℝ)/N d Y = 1/(N d Y:ℝ)^(1/4:ℝ) := by
    calc
      _ = (N d Y:ℝ)^((1/4:ℝ)+(1/2:ℝ))/(N d Y:ℝ)^(1:ℝ) := by rw [rpow_add hNpos,rpow_one]
      _ = (N d Y:ℝ)^((1/4:ℝ)+(1/2:ℝ)-1) := (rpow_sub hNpos _ _).symm
      _ = (N d Y:ℝ)^(-(1/4:ℝ)) := by congr 1; norm_num
      _ = _ := by simp only [rpow_neg hNpos.le,one_div]
  unfold repeatedBoundary
  calc
    _ = 4*((D d Y:ℝ)*(Q d Y:ℝ))*(Nat.sqrt (3*N d Y):ℝ)*(Nat.log 2 (3*N d Y):ℝ)/N d Y := by ring
    _ ≤ 4*(N d Y:ℝ)^(1/4:ℝ)*(2*(N d Y:ℝ)^(1/2:ℝ))*((2/log 2)*log (N d Y:ℝ))/N d Y := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      gcongr
    _ = (16/log 2)*(log (N d Y:ℝ)/(N d Y:ℝ)^(1/4:ℝ)) := by
      calc
        _ = (16/log 2)*log (N d Y:ℝ)*((N d Y:ℝ)^(1/4:ℝ)*(N d Y:ℝ)^(1/2:ℝ)/N d Y) := by ring
        _ = _ := by rw [hpow]; ring

/-- The repeated-prime event has the literal two-over-D mean bound. -/
theorem repeatedMoment_le_two_div_eventually :
    ∀ᶠ Y in atTop, repeatedMomentBound (N d Y) (Q d Y) (D d Y) (3*N d Y) ≤ 2/(D d Y:ℝ) := by
  filter_upwards [(D_boundary_tendsto_zero d).eventually_le_const (by norm_num : (0:ℝ)<1)] with Y hb
  have hd : (0:ℝ)<D d Y := by exact_mod_cast D_pos d Y
  have hb' : repeatedBoundary d Y≤1/(D d Y:ℝ) := (le_div_iff₀ hd).mpr (by nlinarith only [hb])
  change 1/(D d Y:ℝ)+repeatedBoundary d Y≤_
  calc
    _ ≤ 1/(D d Y:ℝ)+1/(D d Y:ℝ) := add_le_add le_rfl hb'
    _ = _ := by ring

#check D_boundary_tendsto_zero
#print axioms D_boundary_tendsto_zero
#check repeatedMoment_le_two_div_eventually
#print axioms repeatedMoment_le_two_div_eventually
end
end LambertDigits.Rates.Arithmetic
