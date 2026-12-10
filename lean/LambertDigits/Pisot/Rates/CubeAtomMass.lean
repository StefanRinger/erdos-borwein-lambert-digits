import LambertDigits.Pisot.Rates.EffectiveScales
import LambertDigits.Rates.Effective.AtomScale

/-! Numerical active-mass thresholds for the signed Pisot atom geometry. -/
noncomputable section
open Finset Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open LambertDigits.Rates.Effective LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical
namespace LambertDigits.Pisot.Rates
variable {a : ℕ}

/-- `thm:rate-pisot`: the real-base lower coefficient.
-/
def cubeLowerCoefficient (a : ℕ) (angle κ : ℝ) : ℝ :=
  log (a:ℝ) * (1/angle+1)^(-1/(2*κ))

/-- `thm:rate-pisot`: required bottom-band length.
-/
def cubeBottomRequirement (a : ℕ) (angle κ : ℝ) : ℝ :=
  max 1 (log (4/cubeLowerCoefficient a angle κ)/log (a:ℝ))

/-- `thm:rate-pisot`: finite height tests for width, gap and mantissas.
-/
def cubeHeightRequirement (a : ℕ) (angle κ c0 CT gap : ℝ) : ℝ :=
  max 8 (max (2*CT*(log (a:ℝ))^(-(2:ℝ)))
    (max (log (10/gap)/log (a:ℝ))
      (angle*(mantissaRealBound κ c0+4))))

/-- `thm:rate-pisot`: an explicit mass threshold for every positive bottom parameter.
-/
def cubeAtomMassThreshold (d : MStarDataDiv a) (padding bottom angle κ c0 CT gap : ℝ) : ℝ :=
  max (signedArithmeticMassThreshold d padding)
    (max (atomMassThreshold d 2 (max 1 bottom) κ c0)
      (max (exp (exp (max 1 (cubeBottomRequirement a angle κ/bottom))))
        (9*(cubeHeightRequirement a angle κ c0 CT gap)^2)))

theorem cube_mass_signed (d : MStarDataDiv a) (padding bottom angle κ c0 CT gap : ℝ) (Y : ℕ)
    (hmass : cubeAtomMassThreshold d padding bottom angle κ c0 CT gap ≤ lambda d Y) :
    signedArithmeticMassThreshold d padding ≤ lambda d Y := (le_max_left _ _).trans hmass

theorem cube_mass_old (d : MStarDataDiv a) (padding bottom angle κ c0 CT gap : ℝ) (Y : ℕ)
    (hmass : cubeAtomMassThreshold d padding bottom angle κ c0 CT gap ≤ lambda d Y) :
    atomMassThreshold d 2 (max 1 bottom) κ c0 ≤ lambda d Y :=
  (le_max_left _ _).trans ((le_max_right _ _).trans hmass)

theorem cube_height_requirement (d : MStarDataDiv a) (padding bottom angle κ c0 CT gap : ℝ)
    (Y : ℕ) (hmass : cubeAtomMassThreshold d padding bottom angle κ c0 CT gap ≤ lambda d Y) :
    cubeHeightRequirement a angle κ c0 CT gap ≤ (cellH d Y:ℝ) := by
  have har := signed_arithmetic_old_tests d padding Y
    (cube_mass_signed d padding bottom angle κ c0 CT gap Y hmass)
  have hH := (cell_height_bounds d 2 Y har).1
  have hreq : 8 ≤ cubeHeightRequirement a angle κ c0 CT gap := le_max_left _ _
  have ht : 9*(cubeHeightRequirement a angle κ c0 CT gap)^2 ≤ lambda d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hmass))
  have hroot := sq_sqrt (d.activeScale_pos (Y:ℝ)).le
  have hroot0 := sqrt_nonneg (lambda d Y)
  nlinarith [(Nat.cast_nonneg (cellH d Y) : (0:ℝ) ≤ cellH d Y)]

theorem cube_bottom_upper (d : MStarDataDiv a) (padding bottom angle κ c0 CT gap : ℝ)
    (Y : ℕ) (hmass : cubeAtomMassThreshold d padding bottom angle κ c0 CT gap ≤ lambda d Y) :
    (L0 d bottom Y:ℝ) ≤ (cellH d Y:ℝ)/8 := by
  have hold := cube_mass_old d padding bottom angle κ c0 CT gap Y hmass
  have har := atom_arithmetic_threshold d 2 (max 1 bottom) κ c0 Y hold
  have hn := nu_ge_198 d 2 Y har
  have hlog := log_nonneg (by linarith : 1 ≤ nu d Y)
  have hL : L0 d bottom Y ≤ L0 d (max 1 bottom) Y := by
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 bottom) (rpow_nonneg (by linarith) _)) hlog
  exact (by exact_mod_cast hL : (L0 d bottom Y:ℝ) ≤ L0 d (max 1 bottom) Y).trans
    (bottom_band_le_height d 2 (le_max_left _ _) Y hold)

theorem cube_lower_coefficient_pos (d : MStarDataDiv a) {angle : ℝ} (ha : 0 < angle) (κ : ℝ) :
    0 < cubeLowerCoefficient a angle κ := by
  have hl : 0 < log (a:ℝ) := log_pos (by exact_mod_cast (show 1<a by have := d.two_le_a; omega))
  exact mul_pos hl (rpow_pos_of_pos (by positivity) _)

theorem cube_bottom_lower (d : MStarDataDiv a) (padding : ℝ) {bottom angle : ℝ}
    (hb : 0 < bottom) (ha : 0 < angle) (κ c0 CT gap : ℝ) (Y : ℕ)
    (hmass : cubeAtomMassThreshold d padding bottom angle κ c0 CT gap ≤ lambda d Y) :
    4*(a:ℝ)^(-(L0 d bottom Y:ℝ)) ≤ cubeLowerCoefficient a angle κ := by
  have har := signed_arithmetic_old_tests d padding Y
    (cube_mass_signed d padding bottom angle κ c0 CT gap Y hmass)
  have hn := nu_ge_198 d 2 Y har
  have ht : exp (exp (max 1 (cubeBottomRequirement a angle κ/bottom))) ≤ lambda d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hmass))
  have he : exp (max 1 (cubeBottomRequirement a angle κ/bottom)) ≤ nu d Y := by
    simpa only [log_exp, nu, activeNu] using log_le_log (exp_pos _) ht
  have hlog : cubeBottomRequirement a angle κ/bottom ≤ log (nu d Y) := by
    exact (le_max_right _ _).trans (by simpa only [log_exp] using log_le_log (exp_pos _) he)
  have hlog0 : 0 ≤ log (nu d Y) := log_nonneg (by linarith)
  have hp : 1 ≤ (nu d Y)^dilationExponent := one_le_rpow (by linarith) dilationExponent_pos.le
  have hL : cubeBottomRequirement a angle κ ≤ (L0 d bottom Y:ℝ) := by
    have hbnd := (div_le_iff₀ hb).mp hlog
    have hmult := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hb.le) hlog0
    have hc := Nat.le_ceil (bottom*(nu d Y)^dilationExponent*log (nu d Y))
    change bottom*(nu d Y)^dilationExponent*log (nu d Y) ≤ (L0 d bottom Y:ℝ) at hc
    nlinarith
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0<a by have := d.two_le_a; omega)
  have hla : 0 < log (a:ℝ) := log_pos (by exact_mod_cast (show 1<a by have := d.two_le_a; omega))
  have hc := cube_lower_coefficient_pos d ha κ
  have hdivide : log (4/cubeLowerCoefficient a angle κ)/log (a:ℝ) ≤ (L0 d bottom Y:ℝ) :=
    (le_max_right _ _).trans hL
  have hlogbound := (div_le_iff₀ hla).mp hdivide
  have hexp := exp_le_exp.mpr hlogbound
  rw [exp_log (by positivity : 0 < 4/cubeLowerCoefficient a angle κ)] at hexp
  have hid : exp ((L0 d bottom Y:ℝ)*log (a:ℝ)) = (a:ℝ)^(L0 d bottom Y:ℝ) := by
    rw [rpow_def_of_pos ha0]; congr 1; ring
  rw [hid] at hexp
  rw [rpow_neg ha0.le, ← div_eq_mul_inv]
  exact (div_le_iff₀ (rpow_pos_of_pos ha0 _)).mpr
    (by have hh := (div_le_iff₀ hc).mp hexp; nlinarith only [hh])

theorem cube_target_test (d : MStarDataDiv a) {κ CT : ℝ} (hk : 2 ≤ κ) (hCT : 0 ≤ CT)
    (Y : ℕ) (hH : 1 ≤ cellH d Y)
    (hreq : 2*CT*(log (a:ℝ))^(-(2:ℝ)) ≤ (cellH d Y:ℝ)) :
    CT*((cellH d Y:ℝ)^(1/(2*κ))*(a:ℝ)^(-(cellH d Y:ℝ))) ≤ 1 := by
  have hHreal : (1:ℝ) ≤ cellH d Y := by exact_mod_cast hH
  have hH0 : (0:ℝ) < cellH d Y := by linarith
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0<a by have := d.two_le_a; omega)
  have hla : 0 < log (a:ℝ) := log_pos (by exact_mod_cast (show 1<a by have := d.two_le_a; omega))
  have hp : (cellH d Y:ℝ)^(1/(2*κ)) ≤ (cellH d Y:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hHreal
      ((div_le_one (by linarith : 0 < 2*κ)).mpr (by linarith : 1 ≤ 2*κ))
  have hf := exp_neg_rpow_le_factorial (t := (cellH d Y:ℝ)) (α := 1) hH0 hla 2
  norm_num only [rpow_one, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat, one_mul] at hf
  have hd : (a:ℝ)^(-(cellH d Y:ℝ)) ≤ 2*(log (a:ℝ))^(-(2:ℝ))*(cellH d Y:ℝ)^(-(2:ℝ)) := by
    rw [rpow_def_of_pos ha0]
    convert hf using 1 <;> ring
  have hh := mul_le_mul hp hd (rpow_nonneg ha0.le _) hH0.le
  have heq : (cellH d Y:ℝ)*(cellH d Y:ℝ)^(-(2:ℝ)) = (cellH d Y:ℝ)⁻¹ := by
    calc
      _ = (cellH d Y:ℝ)^(1:ℝ)*(cellH d Y:ℝ)^(-(2:ℝ)) := by rw [rpow_one]
      _ = (cellH d Y:ℝ)^((1:ℝ)+(-(2:ℝ))) := (rpow_add hH0 _ _).symm
      _ = _ := by norm_num; exact rpow_neg_one _
  have heq2 : CT*((cellH d Y:ℝ)*(2*(log (a:ℝ))^(-(2:ℝ))*(cellH d Y:ℝ)^(-(2:ℝ)))) =
      (2*CT*(log (a:ℝ))^(-(2:ℝ)))/(cellH d Y:ℝ) := by
    calc
      _ = (2*CT*(log (a:ℝ))^(-(2:ℝ)))*((cellH d Y:ℝ)*(cellH d Y:ℝ)^(-(2:ℝ))) := by ring
      _ = _ := by rw [heq]; ring
  have hh2 := mul_le_mul_of_nonneg_left hh hCT
  rw [heq2] at hh2
  exact hh2.trans ((div_le_one hH0).mpr hreq)

theorem cube_gap_test (d : MStarDataDiv a) {gap : ℝ} (hg : 0 < gap) (Y : ℕ)
    (hH : log (10/gap)/log (a:ℝ) ≤ (cellH d Y:ℝ)) :
    5*(a:ℝ)^(-(cellH d Y:ℝ)) < gap := by
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0<a by have := d.two_le_a; omega)
  have hla : 0 < log (a:ℝ) := log_pos (by exact_mod_cast (show 1<a by have := d.two_le_a; omega))
  have he := exp_le_exp.mpr ((div_le_iff₀ hla).mp hH)
  rw [exp_log (by positivity : 0 < 10/gap)] at he
  have hid : exp ((cellH d Y:ℝ)*log (a:ℝ)) = (a:ℝ)^(cellH d Y:ℝ) := by
    rw [rpow_def_of_pos ha0]; congr 1; ring
  rw [hid] at he
  rw [rpow_neg ha0.le, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (rpow_pos_of_pos ha0 _)).mpr
  have hh := (div_le_iff₀ hg).mp he
  nlinarith

theorem cube_read_length_test (d : MStarDataDiv a) {padding : ℝ} (hp : 0 ≤ padding)
    (bottom angle κ c0 CT gap : ℝ) (Y : ℕ)
    (hmass : cubeAtomMassThreshold d padding bottom angle κ c0 CT gap ≤ lambda d Y) :
    (multiplicativeLPrime d padding Y:ℝ) ≤ 128*(cellH d Y:ℝ)^4 := by
  have hs := cube_mass_signed d padding bottom angle κ c0 CT gap Y hmass
  have hJ := signed_reading_length_of_mass d hp Y hs
  have har := signed_arithmetic_old_tests d padding Y hs
  have hm := (cell_height_bounds d 2 Y har).2.2
  have hsq := pow_le_pow_left₀ (d.activeScale_pos (Y:ℝ)).le hm 2
  unfold multiplicativeLPrime
  push_cast at hJ ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) (multiplicativeH d padding Y)]

theorem cube_window_test (d : MStarDataDiv a) (padding bottom : ℝ) {angle : ℝ}
    (ha : 0 < angle) (κ c0 CT gap : ℝ) (Y : ℕ)
    (hmass : cubeAtomMassThreshold d padding bottom angle κ c0 CT gap ≤ lambda d Y) :
    angle*((explicitMantissaThreshold κ c0:ℝ)+3) ≤ (cellH d Y:ℝ) := by
  have hbound0 : 0 ≤ mantissaRealBound κ c0 :=
    le_trans (by norm_num : (0:ℝ) ≤ 4) (le_max_left _ _)
  have hceil := (Nat.ceil_lt_add_one hbound0).le
  change (explicitMantissaThreshold κ c0:ℝ) ≤ mantissaRealBound κ c0+1 at hceil
  have hh := cube_height_requirement d padding bottom angle κ c0 CT gap Y hmass
  have hw : angle*(mantissaRealBound κ c0+4) ≤ (cellH d Y:ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh))
  nlinarith

end LambertDigits.Pisot.Rates
