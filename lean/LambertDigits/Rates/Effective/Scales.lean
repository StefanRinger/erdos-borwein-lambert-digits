import LambertDigits.Rates.ArithmeticModelExplicit
import LambertDigits.Rates.ArithmeticRemainderTwentyFiveBudget
import LambertDigits.Rates.ExplicitPowerThresholds

/-! # Explicit common arithmetic scale bounds

`thm:rate`: every bound below holds at every
mass above its displayed threshold. No asymptotic witness enters a
threshold definition.
-/

noncomputable section
open Finset Real LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Normality.Divergence
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

namespace LambertDigits.Rates.Effective

variable {a : ℕ}

/-- The literal linear coefficient of the tail padding. -/
def tailPaddingSlope (d : MStarDataDiv a) (B : ℕ) : ℝ :=
  4 / (d.tailExponent * log (B : ℝ))

/-- A finite arithmetic bound for all exceptional primes and the
repeated-factor entropy test. Only the local growth data occur. -/
def dilationRequirement (d : MStarDataDiv a) : ℝ :=
  max 72 (max (∑ p ∈ d.S₀, (p : ℝ)) (4 * log (8 * (d.K + 1)^2)))

/-- A common logarithmic mass threshold for the optimized dilation. -/
def arithmeticNuThreshold (d : MStarDataDiv a) : ℝ :=
  max 401 (max (2 * log 4)
    (max (inversePowerThreshold 2 (1 - dilationExponent))
      ((log (dilationRequirement d + 2)) ^ (1 / dilationExponent))))

/-- A numerical lower sample bound controlling both AP boundary errors. -/
def boundarySampleThreshold : ℝ :=
  max (inversePowerThreshold 24 (5 / 24))
    (inversePowerThreshold (128 / log 2) (1 / 8))

/-- `thm:rate`: a single explicit mass threshold for the
arithmetic Q1--Q3 tests. The later atom, coverage and final rate tests
are separate from this arithmetic threshold.
-/
def arithmeticMassThreshold (d : MStarDataDiv a) (B : ℕ) : ℝ :=
  max (exp (arithmeticNuThreshold d))
    (max (4 * tailPaddingSlope d B + 16) (boundarySampleThreshold + 2))

theorem nu_ge_arithmeticThreshold (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    arithmeticNuThreshold d ≤ nu d Y := by
  have h := (le_max_left _ _).trans hmass
  have hl := log_le_log (exp_pos (arithmeticNuThreshold d)) h
  simpa only [log_exp, nu, activeNu] using hl

theorem mass_ge_exp401 (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    exp 401 ≤ lambda d Y := by
  exact (exp_le_exp.mpr (le_max_left _ _)).trans
    ((le_max_left _ _).trans hmass)

theorem mass_ge_4096 (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    4096 ≤ lambda d Y := by
  have h := mass_ge_exp401 d B Y hmass
  linarith [LambertDigits.Rates.Arithmetic.exp_401_large]

theorem nu_ge_198 (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    198 ≤ nu d Y := by
  have h := (le_max_left _ _).trans (nu_ge_arithmeticThreshold d B Y hmass)
  linarith

theorem tailPaddingSlope_pos (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B) :
    0 < tailPaddingSlope d B := by
  exact div_pos (by norm_num) (mul_pos d.tailExponent_pos
    (log_pos (by exact_mod_cast (show 1 < B by omega))))

theorem dilation_le_quarter_mass (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    (D d Y : ℝ) ≤ lambda d Y / 4 := by
  have hν := nu_ge_arithmeticThreshold d B Y hmass
  have hn := activeNu_pos d (Y : ℝ)
  have ht : inversePowerThreshold 2 (1 - dilationExponent) ≤ nu d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν))
  have he := inverse_power_le_one_of_threshold
    (by linarith [dilationExponent_bounds.2] : 0 < 1 - dilationExponent) ht
  have hp : (nu d Y) ^ dilationExponent ≤ nu d Y / 2 := by
    have hh := mul_le_mul_of_nonneg_right he hn.le
    have hid : (nu d Y)^(-(1-dilationExponent)) * nu d Y =
        (nu d Y)^dilationExponent := by
      calc
        _ = (nu d Y)^(-(1-dilationExponent)) * (nu d Y)^(1:ℝ) := by rw [rpow_one]
        _ = (nu d Y)^(-(1-dilationExponent)+1) := (rpow_add hn _ _).symm
        _ = _ := by congr 1; ring
    nlinarith only [hh, hid]
  have hlog : 2 * log 4 ≤ nu d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  calc
    (D d Y : ℝ) ≤ exp ((nu d Y)^dilationExponent) := optimizedDilation_le_exp d Y
    _ ≤ exp (nu d Y - log 4) := exp_le_exp.mpr (by linarith)
    _ = lambda d Y / 4 := by
      rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 4)]
      rw [show nu d Y = log (lambda d Y) from rfl, exp_log (d.activeScale_pos _)]

theorem dilation_ge_requirement (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    dilationRequirement d ≤ (D d Y : ℝ) := by
  have hν := nu_ge_arithmeticThreshold d B Y hmass
  have hR : 72 ≤ dilationRequirement d := le_max_left _ _
  have hL : 0 ≤ log (dilationRequirement d + 2) := log_nonneg (by linarith)
  have ht : (log (dilationRequirement d + 2))^(1/dilationExponent) ≤ nu d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν))
  have hp := rpow_le_rpow (rpow_nonneg hL _) ht dilationExponent_pos.le
  rw [← rpow_mul hL, one_div_mul_cancel dilationExponent_pos.ne', rpow_one] at hp
  have he := exp_le_exp.mpr hp
  rw [exp_log (by linarith : 0 < dilationRequirement d + 2)] at he
  have hf := Nat.lt_floor_add_one (exp ((nu d Y)^dilationExponent))
  change exp ((nu d Y)^dilationExponent) < (D d Y : ℝ) + 1 at hf
  linarith

theorem read_length_bounds (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B) (Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    ((J d B Y + 1 : ℕ) : ℝ) ≤ 2 * lambda d Y^2 ∧
      ((J d B Y + 1 : ℕ) : ℝ) ≤ (3/2:ℝ) * (ell d Y : ℝ) := by
  have hC := tailPaddingSlope_pos d hB
  have hmass0 := d.activeScale_pos (Y : ℝ)
  have ht : 4 * tailPaddingSlope d B + 16 ≤ lambda d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hmass)
  have hf : (ell d Y : ℝ) ≤ lambda d Y^2 := Nat.floor_le (sq_nonneg _)
  have hf' : lambda d Y^2 < (ell d Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpad : (d.tailPaddingNat B Y : ℝ) < tailPaddingSlope d B * lambda d Y + 1 := by
    change (⌈4 * lambda d Y / (d.tailExponent * log (B : ℝ))⌉₊ : ℝ) < _
    rw [show 4 * lambda d Y / (d.tailExponent * log (B : ℝ)) =
      tailPaddingSlope d B * lambda d Y by unfold tailPaddingSlope; ring]
    exact Nat.ceil_lt_add_one (mul_nonneg hC.le hmass0.le)
  have hmul := mul_nonneg (sub_nonneg.mpr ht) hmass0.le
  change (((d.wordLengthNat Y + d.tailPaddingNat B Y + 1 : ℕ) : ℝ) ≤ _) ∧
    (((d.wordLengthNat Y + d.tailPaddingNat B Y + 1 : ℕ) : ℝ) ≤ _)
  push_cast
  change ((ell d Y : ℝ) + (d.tailPaddingNat B Y : ℝ) + 1 ≤ _) ∧
    ((ell d Y : ℝ) + (d.tailPaddingNat B Y : ℝ) + 1 ≤ _)
  constructor <;> nlinarith

theorem fourth_power_le_log_scale (d : MStarDataDiv a) (Y : ℕ)
    (hmass : 4096 ≤ lambda d Y) :
    92 * lambda d Y^4 ≤ log (Y : ℝ) := by
  obtain ⟨hY, hlY⟩ := lambda_large_scale d Y hmass
  have hmass0 := d.activeScale_pos (Y : ℝ)
  have hh : lambda d Y / 2 ≤ lambda d Y - 98 := by linarith
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ lambda d Y/2) hh 6
  have he := pow_div_factorial_le_exp (lambda d Y-98) (by linarith : 0 ≤ lambda d Y-98) 6
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat] at he
  have hp' : lambda d Y^6 / 46080 ≤ exp (lambda d Y-98) := by
    have hb := div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 720)
    have hid : (lambda d Y/2)^6/720 = lambda d Y^6/46080 := by ring
    rw [hid] at hb
    exact hb.trans (by convert he using 1 <;> norm_num)
  have hsquare : (92*46080:ℝ) ≤ lambda d Y^2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hsquare (pow_nonneg hmass0.le 4)
  have hpoly : 92 * lambda d Y^4 ≤ lambda d Y^6/46080 := by nlinarith only [hprod]
  exact (hpoly.trans hp').trans hlY

theorem log_modulus_le_two_mass_sq (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    log (Q d Y : ℝ) ≤ 2 * lambda d Y^2 := by
  have hDreal := (le_max_left _ _).trans (dilation_ge_requirement d B Y hmass)
  have hD : 2 ≤ D d Y := by exact_mod_cast (show (2:ℝ) ≤ D d Y by linarith)
  have hlog := log_dilationCRTModulus_le hD
  change log (Q d Y : ℝ) ≤ 2 * (D d Y : ℝ)^2 at hlog
  have hmass0 := d.activeScale_pos (Y : ℝ)
  have hDb := dilation_le_quarter_mass d B Y hmass
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (D d Y))
    (show (D d Y : ℝ) ≤ lambda d Y by linarith) 2
  linarith

theorem modulus_eighth_bound (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    (Q d Y : ℝ) ≤ (N d Y : ℝ)^(1/8:ℝ) := by
  have hmass0 := mass_ge_4096 d B Y hmass
  obtain ⟨hY, _⟩ := lambda_large_scale d Y hmass0
  have hY0 : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hYN : (Y:ℝ) ≤ N d Y := by exact_mod_cast Y_le_N d Y
  have hN0 : (0:ℝ) < N d Y := hY0.trans_le hYN
  have hlogN := (fourth_power_le_log_scale d Y hmass0).trans (log_le_log hY0 hYN)
  have hlogQ := log_modulus_le_two_mass_sq d B Y hmass
  have hpoly : 16 * lambda d Y^2 ≤ 92 * lambda d Y^4 := by
    have hs : 16 ≤ 92 * lambda d Y^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (lambda d Y))
    nlinarith only [hh]
  calc
    (Q d Y : ℝ) = exp (log (Q d Y : ℝ)) := (exp_log (by exact_mod_cast Q_pos d Y)).symm
    _ ≤ exp (log (N d Y : ℝ) * (1/8:ℝ)) := exp_le_exp.mpr (by linarith)
    _ = (N d Y : ℝ)^(1/8:ℝ) := (rpow_def_of_pos hN0 _).symm

theorem dilation_le_small_cutoff (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) : D d Y ≤ w d Y := by
  apply Nat.le_floor
  have hD := dilation_le_quarter_mass d B Y hmass
  have hmass0 := d.activeScale_ge_two (Y : ℝ)
  have hp : lambda d Y ≤ lambda d Y^12 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ lambda d Y)
      (by decide : (1:ℕ) ≤ 12)
  linarith

/-- Every component of the full Q1 model test follows from this one
explicit mass bound, uniformly at all subsequent scales. -/
theorem count_model_bound_of_mass (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B)
    (Y : ℕ) (hmass : arithmeticMassThreshold d B ≤ lambda d Y)
    (s : Fin (Q d Y)) : countModelTV d B Y s.val ≤ 4 / lambda d Y^4 := by
  have hD := dilation_le_quarter_mass d B Y hmass
  have hJ := (read_length_bounds d hB Y hmass).1
  have hmass0 := d.activeScale_ge_two (Y : ℝ)
  have hR : (countDimension d B Y : ℝ) ≤ lambda d Y^3 := by
    have hm := mul_le_mul hD hJ (by positivity : 0 ≤ ((J d B Y+1:ℕ):ℝ))
      (by linarith : 0 ≤ lambda d Y/4)
    unfold countDimension
    push_cast at hm ⊢
    nlinarith [sq_nonneg (lambda d Y-2)]
  exact countModelTV_bound_at d B Y (mass_ge_exp401 d B Y hmass)
    (modulus_eighth_bound d B Y hmass) hR (dilation_le_small_cutoff d B Y hmass) s

end LambertDigits.Rates.Effective
