import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ExponentialParameter
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.APRemainderBudget
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PrimeCountingDensity

/-!
# The genuine AP boundary errors vanish at the literal paper scales

All three errors below retain the actual CRT modulus and actual sample
length N=D*Y. The complete upper read range is bounded by 3*N.
-/

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open APMoments
open scoped Classical Topology
noncomputable section

theorem nat_log_two_le_log {X : ℕ} (hX : 0 < X) :
    (Nat.log 2 X : ℝ) ≤ log (X : ℝ) / log 2 := by
  have hp : (2 : ℝ) ^ Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 hX.ne'
  have hh := log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hp
  rw [log_pow] at hh
  exact (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr hh

theorem boundary_sqrt_le (x : ℕ) :
    (Nat.sqrt (3 * x) : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ) := by
  have hs : (Nat.sqrt (3 * x) : ℝ)^2 ≤ 3 * (x : ℝ) := by
    exact_mod_cast (show (Nat.sqrt (3 * x))^2 ≤ 3*x by
      simpa only [pow_two] using Nat.sqrt_le (3*x))
  have hp : ((x : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg x)]
    norm_num
  have hp0 := rpow_nonneg (Nat.cast_nonneg x) (1 / 2 : ℝ)
  have hs0 : (0 : ℝ) ≤ Nat.sqrt (3*x) := Nat.cast_nonneg _
  nlinarith

theorem boundary_log_le {x : ℕ} (hx : 3 ≤ x) :
    (Nat.log 2 (3*x) : ℝ) ≤ (2 / log 2) * log (x : ℝ) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have h3 : log (3 : ℝ) ≤ log (x : ℝ) := log_le_log (by norm_num) (by exact_mod_cast hx)
  have h := nat_log_two_le_log (show 0 < 3*x by omega)
  have he : log ((3*x : ℕ) : ℝ) ≤ 2 * log (x : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) hx0.ne']
    linarith
  exact h.trans ((div_le_div_of_nonneg_right he (log_pos (by norm_num : (1 : ℝ) < 2)).le).trans_eq (by ring))

def boundary (Y : ℕ) : ℝ :=
  4 * (Q Y : ℝ) * (Nat.sqrt (3*N Y) : ℝ) * (Nat.log 2 (3*N Y) : ℝ) / N Y

theorem boundary_tendsto_zero : Tendsto boundary atTop (𝓝 0) := by
  have hlim := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).tendsto_div_nhds_zero.comp
    N_tendsto).const_mul (16 / log 2)
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' (Eventually.of_forall fun Y => by unfold boundary; positivity) _ hlim
  filter_upwards [Q_le_N_rpow_eventually (1/4) (by norm_num),
    N_tendsto.eventually_ge_atTop 3] with Y hQ hN
  have hNnat : 3 ≤ N Y := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N Y := by linarith
  have hs := boundary_sqrt_le (N Y)
  have hl := boundary_log_le hNnat
  have hpow : (N Y : ℝ) ^ (1/4 : ℝ) * (N Y : ℝ) ^ (1/2 : ℝ) / N Y =
      1 / (N Y : ℝ) ^ (1/4 : ℝ) := by
    calc
      _ = (N Y : ℝ) ^ ((1/4 : ℝ)+(1/2 : ℝ)) / (N Y : ℝ) ^ (1 : ℝ) := by
        rw [rpow_add hNpos, rpow_one]
      _ = (N Y : ℝ) ^ ((1/4 : ℝ)+(1/2 : ℝ)-1) := (rpow_sub hNpos _ _).symm
      _ = (N Y : ℝ) ^ (-(1/4 : ℝ)) := by congr 1; norm_num
      _ = _ := by simp only [rpow_neg hNpos.le, one_div]
  unfold boundary
  calc
    _ ≤ 4 * (N Y : ℝ)^(1/4 : ℝ) * (2*(N Y : ℝ)^(1/2 : ℝ)) *
        ((2/log 2)*log (N Y : ℝ)) / N Y := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      gcongr
    _ = (16/log 2) * (log (N Y : ℝ)/(N Y : ℝ)^(1/4 : ℝ)) := by
      calc
        _ = (16/log 2)*log (N Y : ℝ) *
          ((N Y : ℝ)^(1/4 : ℝ)*(N Y : ℝ)^(1/2 : ℝ)/N Y) := by ring
        _ = _ := by rw [hpow]; ring

theorem outside_boundary_tendsto_zero :
    Tendsto (fun Y => 4*(Q Y : ℝ)*(Nat.sqrt (3*N Y) : ℝ)/N Y) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ boundary_tendsto_zero
  filter_upwards [N_tendsto.eventually_ge_atTop 1] with Y hN
  have hNnat : 1 ≤ N Y := by exact_mod_cast hN
  have hl : 1 ≤ Nat.log 2 (3*N Y) :=
    (Nat.le_log_iff_pow_le (by norm_num : 1 < (2 : ℕ)) (by omega)).mpr (by omega)
  have hlr : (1 : ℝ) ≤ Nat.log 2 (3*N Y) := by exact_mod_cast hl
  unfold boundary
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hlr
    (show 0 ≤ 4*(Q Y : ℝ)*(Nat.sqrt (3*N Y) : ℝ) by positivity)

theorem small_boundary_tendsto_zero :
    Tendsto (fun Y => 4*(Q Y : ℝ)*(Nat.log 2 (3*N Y) : ℝ)/N Y) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ boundary_tendsto_zero
  filter_upwards [N_tendsto.eventually_ge_atTop 1] with Y hN
  have hNnat : 1 ≤ N Y := by exact_mod_cast hN
  have hs : 1 ≤ Nat.sqrt (3*N Y) := Nat.le_sqrt.mpr (by omega)
  have hsr : (1 : ℝ) ≤ Nat.sqrt (3*N Y) := by exact_mod_cast hs
  unfold boundary
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (show 0 ≤ 4*(Q Y : ℝ)*(Nat.log 2 (3*N Y) : ℝ) by positivity)
    (sub_nonneg.mpr hsr)]

theorem repeatedMoment_tendsto_zero :
    Tendsto (fun Y => repeatedMomentBound (N Y) (Q Y) (D Y) (3*N Y)) atTop (𝓝 0) := by
  have hd := (tendsto_natCast_atTop_atTop.comp D_tendsto :
    Tendsto (fun Y => (D Y : ℝ)) atTop atTop).inv_tendsto_atTop
  simpa only [repeatedMomentBound, boundary, one_div, Pi.inv_apply, Function.comp_def, zero_add]
    using hd.add boundary_tendsto_zero

theorem smallMoment_tendsto_one :
    Tendsto (fun Y => smallResidualMomentBound (N Y) (Q Y) (3*N Y)) atTop (𝓝 1) := by
  simpa only [smallResidualMomentBound, add_zero] using small_boundary_tendsto_zero.const_add 1

theorem small_prime_entropy_tendsto_zero :
    Tendsto (fun Y => (((smallPrimeWindow (D Y)).card : ℝ)/(D Y : ℝ)) *
      natMeanEntropyBound (smallResidualMomentBound (N Y) (Q Y) (3*N Y))) atTop (𝓝 0) := by
  have hp := smallPrimeWindow_card_div_tendsto_zero_comp D_tendsto
  have hs := continuous_natMeanEntropyBound.continuousAt.tendsto.comp smallMoment_tendsto_one
  simpa only [Function.comp_def, zero_mul] using hp.mul hs

theorem Q_div_N_tendsto_zero : Tendsto (fun Y => (Q Y : ℝ)/(N Y : ℝ)) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/4)).comp N_tendsto
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [Q_le_N_rpow_eventually (1/4) (by norm_num),
    N_tendsto.eventually_gt_atTop 0] with Y hQ hN
  have h := div_le_div_of_nonneg_right hQ hN.le
  apply h.trans_eq
  calc
    _ = (N Y : ℝ) ^ ((1/4 : ℝ) - 1) := by
      rw [rpow_sub hN, rpow_one]
    _ = _ := by congr 1; norm_num

theorem AP_size_eventually : ∀ᶠ Y in atTop, 2*Q Y ≤ N Y := by
  filter_upwards [Q_div_N_tendsto_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    N_tendsto.eventually_gt_atTop 0] with Y h hN
  have hh := (div_le_iff₀ hN).mp h
  have hn : 2 * (Q Y : ℝ) ≤ N Y := by linarith
  exact_mod_cast hn

#print axioms boundary_tendsto_zero
#print axioms repeatedMoment_tendsto_zero
#print axioms small_prime_entropy_tendsto_zero
#print axioms AP_size_eventually

end
end LambertDigits.Resonance.Geometry.Converse.ExponentialParameters
