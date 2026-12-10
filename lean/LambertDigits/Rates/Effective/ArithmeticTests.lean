import LambertDigits.Rates.Effective.Scales
import LambertDigits.Rates.Effective.Mask

/-! # Q2 and Q3 at every sufficiently large active mass

All numerical scale tests are consequences of `arithmeticMassThreshold`.
The statements retain the literal `25` in Q2 and the literal `30` in Q3.
-/

noncomputable section
open Finset Real LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Normality.Divergence
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.ZeroBlocks APMoments
open scoped Classical

namespace LambertDigits.Rates.Effective
variable {a : ℕ}

theorem sample_ge_boundaryThreshold (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    boundarySampleThreshold ≤ (N d Y : ℝ) := by
  have ht : boundarySampleThreshold + 2 ≤ lambda d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hmass)
  have hcrude := activeMass_nat_le d.P₀ Y
  change lambda d Y ≤ (Y : ℝ) + 2 at hcrude
  have hYN : (Y : ℝ) ≤ N d Y := by exact_mod_cast Y_le_N d Y
  linarith

theorem two_modulus_le_sample (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    2 * Q d Y ≤ N d Y := by
  have hmass0 := mass_ge_4096 d B Y hmass
  obtain ⟨hY, _⟩ := lambda_large_scale d Y hmass0
  have hY0 : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hYN : (Y:ℝ) ≤ N d Y := by exact_mod_cast Y_le_N d Y
  have hN0 : (0:ℝ) < N d Y := hY0.trans_le hYN
  have hlogN := (fourth_power_le_log_scale d Y hmass0).trans (log_le_log hY0 hYN)
  have hlogQ := log_modulus_le_two_mass_sq d B Y hmass
  have hpoly : 1 + 2 * lambda d Y^2 ≤ 92 * lambda d Y^4 := by
    have hs : 3 ≤ 92 * lambda d Y^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (lambda d Y))
    nlinarith only [hh, hmass0]
  have hlog : log (2 * (Q d Y : ℝ)) ≤ log (N d Y : ℝ) := by
    rw [log_mul (by norm_num) (by exact_mod_cast (Q_pos d Y).ne')]
    linarith [LambertDigits.Rates.erdos_log_two_upper]
  have h := exp_le_exp.mpr hlog
  rw [exp_log (mul_pos (by norm_num) (by exact_mod_cast Q_pos d Y)), exp_log hN0] at h
  exact_mod_cast h

theorem offsets_le_sample (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B) (Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) : T d B Y ≤ N d Y := by
  have hmass0 := mass_ge_4096 d B Y hmass
  have hJ := (read_length_bounds d hB Y hmass).1
  have hlY := fourth_power_le_log_scale d Y hmass0
  have hY := log_le_self (Nat.cast_nonneg Y : (0:ℝ) ≤ Y)
  have hpoly : 2 * lambda d Y^2 ≤ 92 * lambda d Y^4 := by
    have hs : 2 ≤ 92 * lambda d Y^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (lambda d Y))
    nlinarith only [hh]
  have hJY : J d B Y + 1 ≤ Y := by
    exact_mod_cast (hJ.trans (hpoly.trans (hlY.trans hY)))
  exact Nat.mul_le_mul_left (D d Y) hJY

theorem exceptional_primes_le_dilation (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    ∀ p ∈ d.S₀, p ≤ D d Y := by
  intro p hp
  have hsum : (p : ℝ) ≤ ∑ q ∈ d.S₀, (q : ℝ) :=
    single_le_sum (fun q _ => Nat.cast_nonneg q) hp
  have hr : (∑ q ∈ d.S₀, (q : ℝ)) ≤ dilationRequirement d :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact_mod_cast (hsum.trans (hr.trans (dilation_ge_requirement d B Y hmass)))

theorem dilation_remainder_tests (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    72 ≤ D d Y ∧ 4 * log (8 * d.majorantBase^2 : ℕ) ≤ (D d Y : ℝ) := by
  have hr := dilation_ge_requirement d B Y hmass
  have h72 : (72:ℝ) ≤ D d Y := (le_max_left _ _).trans hr
  refine ⟨by exact_mod_cast h72, ?_⟩
  have hK0 : 0 ≤ d.K := by linarith [d.two_le_K]
  have hm : (d.majorantBase : ℝ) < d.K + 1 := Nat.ceil_lt_add_one hK0
  have hlog := log_le_log (by
    have hh := d.two_le_majorantBase
    exact_mod_cast (by nlinarith : 0 < 8 * d.majorantBase^2))
    (show (8 * d.majorantBase^2 : ℕ) ≤ 8 * (d.K+1)^2 by
      push_cast
      nlinarith [(Nat.cast_nonneg d.majorantBase : (0:ℝ) ≤ d.majorantBase)])
  have hR : 4 * log (8 * (d.K+1)^2) ≤ dilationRequirement d :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith

theorem word_length_ge_two (d : MStarDataDiv a) (Y : ℕ) : 2 ≤ ell d Y := by
  apply Nat.le_floor
  have h := d.activeScale_ge_two (Y : ℝ)
  norm_num only [Nat.cast_ofNat]
  nlinarith

theorem variance_cut_size (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    3 * N d Y < (varianceCut d Y + 1)^4 := by
  have hmass0 := mass_ge_4096 d B Y hmass
  have hc := activeMass_nat_le d.P₀ Y
  change lambda d Y ≤ (Y:ℝ)+2 at hc
  have hY : 27 ≤ Y := by exact_mod_cast (show (27:ℝ) ≤ Y by linarith)
  have hN : 27 ≤ N d Y := hY.trans (Y_le_N d Y)
  have hr : ((N d Y : ℝ)^(1/3:ℝ))^3 = N d Y := by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hf : (N d Y : ℝ)^(1/3:ℝ) < (varianceCut d Y : ℝ)+1 := Nat.lt_floor_add_one _
  have hcube := pow_lt_pow_left₀ hf (rpow_nonneg (Nat.cast_nonneg _) _)
    (by decide : (3:ℕ) ≠ 0)
  rw [hr] at hcube
  have hcubeNat : N d Y < (varianceCut d Y+1)^3 := by exact_mod_cast hcube
  have hcut : 3 ≤ varianceCut d Y := by
    by_contra hn
    have hsmall : varianceCut d Y+1 ≤ 3 := by omega
    have hp := Nat.pow_le_pow_left hsmall 3
    norm_num at hp
    omega
  calc
    3 * N d Y < 3 * (varianceCut d Y+1)^3 := Nat.mul_lt_mul_of_pos_left hcubeNat (by decide)
    _ ≤ (varianceCut d Y+1) * (varianceCut d Y+1)^3 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem variance_boundary_le_one (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) : varianceBoundary d Y ≤ 1 := by
  have hQ := modulus_eighth_bound d B Y hmass
  have ht := sample_ge_boundaryThreshold d B Y hmass
  have ht' : inversePowerThreshold 24 (5/24) ≤ (N d Y : ℝ) := (le_max_left _ _).trans ht
  have hN1 : (1:ℝ) ≤ N d Y := (le_max_left _ _).trans ht'
  have hN : (0:ℝ) < N d Y := by linarith
  have hC : (varianceCut d Y : ℝ) ≤ (N d Y : ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  have hbound : varianceBoundary d Y ≤ 24 * (N d Y : ℝ)^(-(5/24:ℝ)) := by
    unfold varianceBoundary
    calc
      _ ≤ 24 * (N d Y : ℝ)^(1/8:ℝ) * ((N d Y : ℝ)^(1/3:ℝ))^2 / N d Y := by gcongr
      _ = _ := by
        rw [← rpow_natCast, ← rpow_mul hN.le]
        have he : (N d Y : ℝ)^(1/8:ℝ) * (N d Y : ℝ)^((1/3:ℝ)*2) / N d Y =
            (N d Y : ℝ)^(-(5/24:ℝ)) := by
          calc
            _ = (N d Y : ℝ)^((1/8:ℝ)+(1/3:ℝ)*2) / (N d Y : ℝ)^(1:ℝ) := by rw [rpow_add hN, rpow_one]
            _ = (N d Y : ℝ)^((1/8:ℝ)+(1/3:ℝ)*2-1) := (rpow_sub hN _ _).symm
            _ = _ := by congr 1; norm_num
        calc
          _ = 24 * ((N d Y : ℝ)^(1/8:ℝ) * (N d Y : ℝ)^((1/3:ℝ)*2) / N d Y) := by ring
          _ = _ := by rw [he]
  exact hbound.trans (inverse_power_le_one_of_threshold (by norm_num) ht')

theorem repeated_boundary_le_one (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    (D d Y : ℝ) * repeatedBoundary d Y ≤ 1 := by
  have hQ := modulus_eighth_bound d B Y hmass
  have ht := sample_ge_boundaryThreshold d B Y hmass
  have ht' : inversePowerThreshold (128/log 2) (1/8) ≤ (N d Y : ℝ) := (le_max_right _ _).trans ht
  have hmass0 := mass_ge_4096 d B Y hmass
  obtain ⟨hY, _⟩ := lambda_large_scale d Y hmass0
  have hNnat : 3 ≤ N d Y := hY.trans (Y_le_N d Y)
  have hNreal : (3:ℝ) ≤ N d Y := by exact_mod_cast hNnat
  have hN : (0:ℝ) < N d Y := by linarith
  have hD : (D d Y : ℝ) ≤ Q d Y := by
    exact_mod_cast Nat.le_of_dvd (Q_pos d Y) (dvd_dilationCRTModulus (D_pos d Y) le_rfl)
  have hDQ : (D d Y : ℝ) * Q d Y ≤ (N d Y : ℝ)^(1/4:ℝ) := by
    calc
      _ ≤ (Q d Y : ℝ) * Q d Y := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)
      _ ≤ (N d Y : ℝ)^(1/8:ℝ) * (N d Y : ℝ)^(1/8:ℝ) := by gcongr
      _ = _ := by rw [← rpow_add hN]; congr 1; norm_num
  have hs := LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.boundary_sqrt_le (N d Y)
  have hl := LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.boundary_log_le hNnat
  have hlog : log (N d Y : ℝ) ≤ 8 * (N d Y : ℝ)^(1/8:ℝ) := by
    have hh := log_pow_le_factorial_rpow (by linarith : (1:ℝ) ≤ N d Y)
      (by norm_num : (0:ℝ) < 1/8) 1
    norm_num [rpow_neg_one] at hh
    exact hh
  have hlog2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hbound : (D d Y : ℝ) * repeatedBoundary d Y ≤
      (128/log 2) * (N d Y : ℝ)^(-(1/8:ℝ)) := by
    unfold repeatedBoundary
    calc
      _ = 4*((D d Y:ℝ)*(Q d Y:ℝ))*(Nat.sqrt (3*N d Y):ℝ)*(Nat.log 2 (3*N d Y):ℝ)/N d Y := by ring
      _ ≤ 4*(N d Y:ℝ)^(1/4:ℝ)*(2*(N d Y:ℝ)^(1/2:ℝ))*((2/log 2)*log (N d Y:ℝ))/N d Y := by
        apply div_le_div_of_nonneg_right _ hN.le
        gcongr
      _ ≤ 4*(N d Y:ℝ)^(1/4:ℝ)*(2*(N d Y:ℝ)^(1/2:ℝ))*((2/log 2)*(8*(N d Y:ℝ)^(1/8:ℝ)))/N d Y := by
        gcongr
      _ = _ := by
        have hp : (N d Y:ℝ)^(1/4:ℝ)*(N d Y:ℝ)^(1/2:ℝ)*(N d Y:ℝ)^(1/8:ℝ)/N d Y =
            (N d Y:ℝ)^(-(1/8:ℝ)) := by
          calc
            _ = (N d Y:ℝ)^((1/4:ℝ)+(1/2:ℝ)+(1/8:ℝ)) / (N d Y:ℝ)^(1:ℝ) := by
              rw [rpow_one, rpow_add hN, rpow_add hN]
            _ = (N d Y:ℝ)^((1/4:ℝ)+(1/2:ℝ)+(1/8:ℝ)-1) := (rpow_sub hN _ _).symm
            _ = _ := by congr 1; norm_num
        calc
          _ = (128/log 2) * ((N d Y:ℝ)^(1/4:ℝ)*(N d Y:ℝ)^(1/2:ℝ)*(N d Y:ℝ)^(1/8:ℝ)/N d Y) := by ring
          _ = _ := by rw [hp]
  exact hbound.trans (inverse_power_le_one_of_threshold (by norm_num) ht')

/-- `thm:rate`, Q3: the complete actual finite mask estimate
holds at every scale above the one explicit arithmetic mass threshold.
-/
theorem paperMembershipBad_of_mass (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B)
    (Y : ℕ) (hmass : arithmeticMassThreshold d B ≤ lambda d Y)
    (s t : ℕ) (ht : t ≤ T d B Y) (L : ℕ) (hL : 0 < L) :
    (apSample (N d Y) (Q d Y) s (Q_pos d Y) (two_modulus_le_sample d B Y hmass)).expectation
      (fun n => if paperMembershipBad d (D d Y)
        (activePrimeWindow d.P₀ (w d Y) (z d Y)) (vbar d Y) L (n+t) then 1 else 0) ≤
      2 / (D d Y : ℝ) + (10*nu d Y + 30)/(L:ℝ)^2 :=
  paperMembershipBad_mass_at d B Y (mass_ge_4096 d B Y hmass) (nu_ge_198 d B Y hmass)
    (variance_cut_size d B Y hmass) (offsets_le_sample d hB Y hmass)
    (variance_boundary_le_one d B Y hmass) (repeated_boundary_le_one d B Y hmass)
    s t ht L hL (two_modulus_le_sample d B Y hmass)

end LambertDigits.Rates.Effective
