import LambertDigits.Rates.Effective.Intensity
import LambertDigits.Rates.EffectiveSelectedAtoms
import LambertDigits.Rates.ScalarBudget

/-! # One explicit mass threshold for the finite atom construction

`thm:rate`, condition Q4. Every parameter in the threshold
is a displayed local coefficient datum, an integer base, or a supplied
finite-type constant. The natural mantissa cutoff is bounded by a
ceiling-free real expression in the threshold definition.
-/

noncomputable section
open Finset Real LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Normality.Divergence
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical
namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- Magnitude of the finite exceptional product, in local input data. -/
def exceptionalMagnitude (d : MStarDataDiv a) : ℝ :=
  |((∏ p ∈ d.S₀, d.H p 0 : ℤ) : ℝ)|

theorem exceptionalMagnitude_eq (d : MStarDataDiv a) :
    exceptionalMagnitude d = |(d.coeff 1 : ℝ)| := by
  rw [d.coeff_one]
  rfl

theorem exceptionalMagnitude_ge_one (d : MStarDataDiv a) : 1 ≤ exceptionalMagnitude d := by
  rw [exceptionalMagnitude_eq]
  have hn : d.coeff 1 ≠ 0 := by exact_mod_cast exceptional_constant_ne_zero d
  have hp : (0:ℤ) < |d.coeff 1| := abs_pos.mpr hn
  have h : (1:ℤ) ≤ |d.coeff 1| := by omega
  exact_mod_cast h

/-- The exceptional coefficient is bounded using only the supplied
local growth constants. The actual factors are not threshold inputs. -/
theorem exceptionalMagnitude_le_growth (d : MStarDataDiv a) :
    exceptionalMagnitude d ≤ d.growthConstant := by
  rw [exceptionalMagnitude_eq]
  simpa using d.exponentialBound 1

/-- The positive lower coefficient required for the actual atom width. -/
def atomLowerCoefficient (a B : ℕ) (κ : ℝ) : ℝ :=
  log (a : ℝ) * (1/logRatio a B + 1)^(-1/(2*κ))

/-- A direct lower bottom-band length. -/
def atomBottomRequirement (a B : ℕ) (κ : ℝ) : ℝ :=
  max 1 (log (4/atomLowerCoefficient a B κ) / log (a : ℝ))

/-- A real upper bound for the original natural mantissa threshold. -/
def mantissaRealBound (κ c0 : ℝ) : ℝ :=
  max 4 ((4/(c0/2)^(1/(κ-1))+1)^(2*κ))

/-- A common height bound for reserves, gaps, windows and coverage. -/
def atomHeightRequirement (d : MStarDataDiv a) (B : ℕ) (κ c0 : ℝ) : ℝ :=
  max 8 (max (2*logRatio a B)
    (max (128*720*(log 2/2)^(-(6:ℝ)))
      (max (log (10*d.growthConstant)/log (a:ℝ))
        (logRatio a B*(mantissaRealBound κ c0+4)))))

/-- A direct logarithmic threshold for the bottom band. -/
def atomNuRequirement (a B : ℕ) (K κ : ℝ) : ℝ :=
  max (9216*(K+1)) (exp (atomBottomRequirement a B κ))

/-- `thm:rate`: one mass threshold for all finite Q4 tests,
uniformly at every later mass.
-/
def atomMassThreshold (d : MStarDataDiv a) (B : ℕ) (K κ c0 : ℝ) : ℝ :=
  max (arithmeticMassThreshold d B)
    (max (exp (atomNuRequirement a B K κ)) (9*(atomHeightRequirement d B κ c0)^2))

theorem atom_arithmetic_threshold (d : MStarDataDiv a) (B : ℕ) (K κ c0 : ℝ) (Y : ℕ)
    (hmass : atomMassThreshold d B K κ c0 ≤ lambda d Y) :
    arithmeticMassThreshold d B ≤ lambda d Y := (le_max_left _ _).trans hmass

theorem atom_nu_requirement (d : MStarDataDiv a) (B : ℕ) (K κ c0 : ℝ) (Y : ℕ)
    (hmass : atomMassThreshold d B K κ c0 ≤ lambda d Y) :
    atomNuRequirement a B K κ ≤ nu d Y := by
  have ht : exp (atomNuRequirement a B K κ) ≤ lambda d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hmass)
  have hh := log_le_log (exp_pos _) ht
  simpa only [log_exp, nu, activeNu] using hh

theorem atom_height_requirement (d : MStarDataDiv a) (B : ℕ) (K κ c0 : ℝ) (Y : ℕ)
    (hmass : atomMassThreshold d B K κ c0 ≤ lambda d Y) :
    atomHeightRequirement d B κ c0 ≤ (cellH d Y : ℝ) := by
  have har := atom_arithmetic_threshold d B K κ c0 Y hmass
  have hH := (cell_height_bounds d B Y har).1
  have hreq : 8 ≤ atomHeightRequirement d B κ c0 := le_max_left _ _
  have ht : 9*(atomHeightRequirement d B κ c0)^2 ≤ lambda d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hmass)
  have hroot := sq_sqrt (d.activeScale_pos (Y:ℝ)).le
  have hroot0 := sqrt_nonneg (lambda d Y)
  nlinarith [(Nat.cast_nonneg (cellH d Y) : (0:ℝ) ≤ cellH d Y)]

theorem bottom_band_le_height (d : MStarDataDiv a) (B : ℕ) {K κ c0 : ℝ}
    (hK : 1 ≤ K) (Y : ℕ) (hmass : atomMassThreshold d B K κ c0 ≤ lambda d Y) :
    (L0 d K Y : ℝ) ≤ (cellH d Y : ℝ)/8 := by
  have har := atom_arithmetic_threshold d B K κ c0 Y hmass
  have hn := nu_ge_198 d B Y har
  have hn0 : 0 < nu d Y := by linarith
  have ht := atom_nu_requirement d B K κ c0 Y hmass
  have hbig : 9216*(K+1) ≤ nu d Y := (le_max_left _ _).trans ht
  have hbase : 0 ≤ K*(nu d Y)^dilationExponent*log (nu d Y) := by
    have hlog := log_nonneg (by linarith : 1 ≤ nu d Y)
    positivity
  have hL : (L0 d K Y : ℝ) ≤ (K+1)*(nu d Y)^2 := by
    have hc := (Nat.ceil_lt_add_one hbase).le
    have hp : (nu d Y)^dilationExponent ≤ nu d Y := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ nu d Y) dilationExponent_bounds.2.le
    have hl := log_le_self hn0.le
    have hmult := mul_le_mul hp hl (log_nonneg (by linarith)) hn0.le
    have hk := mul_le_mul_of_nonneg_left hmult (by linarith : 0 ≤ K)
    change (L0 d K Y : ℝ) ≤ K*(nu d Y)^dilationExponent*log (nu d Y)+1 at hc
    nlinarith
  have he := pow_div_factorial_le_exp (nu d Y/2) (by linarith : 0 ≤ nu d Y/2) 4
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat] at he
  have hsq : 9216*(K+1) ≤ (nu d Y)^2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_right hsq (sq_nonneg (nu d Y))
  have hexp : 24*(K+1)*(nu d Y)^2 ≤ exp (nu d Y/2) := by nlinarith only [hp, he]
  have hid : exp (nu d Y/2) = sqrt (lambda d Y) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (d.activeScale_pos _)]
    congr 1
    change log (lambda d Y)/2 = log (lambda d Y)*(1/2:ℝ)
    ring
  rw [hid] at hexp
  have hH := (cell_height_bounds d B Y har).1
  nlinarith

theorem atom_lower_coefficient_pos (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B) (κ : ℝ) :
    0 < atomLowerCoefficient a B κ := by
  have ha := logRatio_pos d.two_le_a hB
  have hla : 0 < log (a:ℝ) := log_pos (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega))
  exact mul_pos hla (rpow_pos_of_pos (by positivity) _)

theorem bottom_band_lower_test (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B)
    {K κ c0 : ℝ} (hK : 1 ≤ K) (Y : ℕ)
    (hmass : atomMassThreshold d B K κ c0 ≤ lambda d Y) :
    4*(a:ℝ)^(-(L0 d K Y:ℝ)) ≤ atomLowerCoefficient a B κ := by
  have har := atom_arithmetic_threshold d B K κ c0 Y hmass
  have hn := nu_ge_198 d B Y har
  have hnu0 : 0 < nu d Y := by linarith
  have ht := atom_nu_requirement d B K κ c0 Y hmass
  have he : exp (atomBottomRequirement a B κ) ≤ nu d Y := (le_max_right _ _).trans ht
  have hlog : atomBottomRequirement a B κ ≤ log (nu d Y) := by
    simpa only [log_exp] using log_le_log (exp_pos _) he
  have hlog0 : 0 ≤ log (nu d Y) := log_nonneg (by linarith)
  have hp : 1 ≤ (nu d Y)^dilationExponent := one_le_rpow (by linarith) dilationExponent_pos.le
  have hL : atomBottomRequirement a B κ ≤ (L0 d K Y : ℝ) := by
    have hkp : 1 ≤ K*(nu d Y)^dilationExponent := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hkp hlog0
    have hc := Nat.le_ceil (K*(nu d Y)^dilationExponent*log (nu d Y))
    change K*(nu d Y)^dilationExponent*log (nu d Y) ≤ (L0 d K Y : ℝ) at hc
    linarith
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by have := d.two_le_a; omega)
  have hla : 0 < log (a:ℝ) := log_pos (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega))
  have hc := atom_lower_coefficient_pos d hB κ
  have hdivide : log (4/atomLowerCoefficient a B κ)/log (a:ℝ) ≤ (L0 d K Y:ℝ) :=
    (le_max_right _ _).trans hL
  have hlogbound := (div_le_iff₀ hla).mp hdivide
  have hexp := exp_le_exp.mpr hlogbound
  rw [exp_log (by positivity : 0 < 4/atomLowerCoefficient a B κ)] at hexp
  have hid : exp ((L0 d K Y:ℝ)*log (a:ℝ)) = (a:ℝ)^(L0 d K Y:ℝ) := by
    rw [rpow_def_of_pos ha0]
    congr 1
    ring
  rw [hid] at hexp
  rw [rpow_neg ha0.le, ← div_eq_mul_inv]
  exact (div_le_iff₀ (rpow_pos_of_pos ha0 _)).mpr
    (by have hh := (div_le_iff₀ hc).mp hexp; nlinarith only [hh])

theorem atom_target_test (d : MStarDataDiv a) {κ : ℝ} (hκ : 2 ≤ κ) (Y : ℕ)
    (hH : 1 ≤ cellH d Y) :
    (1/|(d.coeff 1:ℝ)|)*((cellH d Y:ℝ)^(1/(2*κ))*(a:ℝ)^(-(cellH d Y:ℝ))) ≤ 1 := by
  have hHreal : (1:ℝ) ≤ cellH d Y := by exact_mod_cast hH
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by have := d.two_le_a; omega)
  have he : 1/(2*κ) ≤ 1 := (div_le_one (by linarith : 0 < 2*κ)).mpr (by linarith)
  have hp : (cellH d Y:ℝ)^(1/(2*κ)) ≤ (cellH d Y:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hHreal he
  have hnat : cellH d Y ≤ a^(cellH d Y) :=
    (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left d.two_le_a _)
  have hpow : (cellH d Y:ℝ)^(1/(2*κ)) ≤ (a:ℝ)^(cellH d Y:ℝ) :=
    hp.trans (by simpa only [rpow_natCast] using (show (cellH d Y:ℝ) ≤ (a:ℝ)^(cellH d Y) by exact_mod_cast hnat))
  have ht : (cellH d Y:ℝ)^(1/(2*κ))*(a:ℝ)^(-(cellH d Y:ℝ)) ≤ 1 := by
    rw [rpow_neg ha0.le, ← div_eq_mul_inv]
    exact (div_le_one (rpow_pos_of_pos ha0 _)).mpr hpow
  have hc : 1 ≤ |(d.coeff 1:ℝ)| := by simpa only [exceptionalMagnitude_eq] using exceptionalMagnitude_ge_one d
  have hi : 0 ≤ 1/|(d.coeff 1:ℝ)| := by positivity
  have hi1 : 1/|(d.coeff 1:ℝ)| ≤ 1 := (div_le_one (by linarith : 0 < |(d.coeff 1:ℝ)|)).mpr hc
  exact (mul_le_mul_of_nonneg_left ht hi).trans (by simpa using hi1)

theorem atom_reserve_test (d : MStarDataDiv a) {κ : ℝ} (hκ : 2 ≤ κ) (Y : ℕ)
    (hH : 1 ≤ cellH d Y)
    (ht : 128*720*(log 2/2)^(-(6:ℝ)) ≤ (cellH d Y:ℝ)) :
    128*((cellH d Y:ℝ)^(4+1/(2*κ))*(a:ℝ)^(-(1/2:ℝ)*cellH d Y)) ≤ 1 := by
  have hHreal : (1:ℝ) ≤ cellH d Y := by exact_mod_cast hH
  have hH0 : (0:ℝ) < cellH d Y := by linarith
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by have := d.two_le_a; omega)
  have hla := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ a by exact_mod_cast d.two_le_a)
  have hc : 0 < log (2:ℝ)/2 := by positivity
  have he : 4+1/(2*κ) ≤ 5 := by
    have h := (div_le_one (by linarith : 0 < 2*κ)).mpr (by linarith : 1 ≤ 2*κ)
    linarith
  have hp : (cellH d Y:ℝ)^(4+1/(2*κ)) ≤ (cellH d Y:ℝ)^5 := by
    simpa only [rpow_ofNat] using rpow_le_rpow_of_exponent_le hHreal he
  have hdecay : (a:ℝ)^(-(1/2:ℝ)*cellH d Y) ≤ exp (-((log 2/2)*(cellH d Y:ℝ))) := by
    rw [rpow_def_of_pos ha0]
    apply exp_le_exp.mpr
    nlinarith
  have hf := exp_neg_rpow_le_factorial (t := (cellH d Y:ℝ)) (α := 1) hH0 hc 6
  norm_num only [rpow_one, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat, one_mul] at hf
  have hmul := mul_le_mul hp (hdecay.trans hf) (rpow_nonneg ha0.le _)
    (pow_nonneg hH0.le 5)
  have hpowers : (cellH d Y:ℝ)^5 * (cellH d Y:ℝ)^(-(6:ℝ)) = (cellH d Y:ℝ)⁻¹ := by
    rw [← rpow_natCast, ← rpow_add hH0]
    norm_num
    exact rpow_neg_one _
  have heq : 128*((cellH d Y:ℝ)^5*(720*(log 2/2)^(-(6:ℝ))*(cellH d Y:ℝ)^(-(6:ℝ)))) =
      (128*720*(log 2/2)^(-(6:ℝ)))/(cellH d Y:ℝ) := by
    calc
      _ = (128*720*(log 2/2)^(-(6:ℝ))) * ((cellH d Y:ℝ)^5*(cellH d Y:ℝ)^(-(6:ℝ))) := by ring
      _ = _ := by rw [hpowers]; ring
  have hb := mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ) ≤ 128)
  rw [heq] at hb
  exact hb.trans ((div_le_one hH0).mpr ht)

theorem atom_gap_test (d : MStarDataDiv a) (Y : ℕ)
    (hH : log (10*d.growthConstant)/log (a:ℝ) ≤ (cellH d Y:ℝ)) :
    5*(a:ℝ)^(-(cellH d Y:ℝ)) < 1/|(d.coeff 1:ℝ)| := by
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by have := d.two_le_a; omega)
  have hla : 0 < log (a:ℝ) := log_pos (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega))
  have hc : 0 < exceptionalMagnitude d := lt_of_lt_of_le (by norm_num) (exceptionalMagnitude_ge_one d)
  have hg := exceptionalMagnitude_le_growth d
  have hlog := (div_le_iff₀ hla).mp hH
  have he := exp_le_exp.mpr hlog
  rw [exp_log (mul_pos (by norm_num : (0:ℝ) < 10) d.growthConstant_pos)] at he
  have hid : exp ((cellH d Y:ℝ)*log (a:ℝ)) = (a:ℝ)^(cellH d Y:ℝ) := by
    rw [rpow_def_of_pos ha0]
    congr 1
    ring
  rw [hid] at he
  rw [← exceptionalMagnitude_eq, rpow_neg ha0.le, ← div_eq_mul_inv]
  apply (div_lt_div_iff₀ (rpow_pos_of_pos ha0 _) hc).mpr
  nlinarith

theorem atom_read_length_test (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B)
    (K κ c0 : ℝ) (Y : ℕ)
    (hmass : atomMassThreshold d B K κ c0 ≤ lambda d Y) :
    (J d B Y : ℝ) ≤ 128*(cellH d Y : ℝ)^4 := by
  have har := atom_arithmetic_threshold d B K κ c0 Y hmass
  have hJ := (read_length_bounds d hB Y har).1
  have hmassH := (cell_height_bounds d B Y har).2.2
  have hsq := pow_le_pow_left₀ (d.activeScale_pos (Y:ℝ)).le hmassH 2
  norm_num only [Nat.cast_add, Nat.cast_one] at hJ
  nlinarith only [hJ, hsq]

theorem atom_mantissa_window_test (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B)
    (K κ c0 : ℝ) (Y : ℕ)
    (hmass : atomMassThreshold d B K κ c0 ≤ lambda d Y) :
    logRatio a B*((explicitMantissaThreshold κ c0 : ℝ)+3) ≤ (cellH d Y : ℝ) := by
  have ha := logRatio_pos d.two_le_a hB
  have hbound0 : 0 ≤ mantissaRealBound κ c0 := by
    exact le_trans (by norm_num : (0:ℝ) ≤ 4) (le_max_left _ _)
  have hceil := (Nat.ceil_lt_add_one hbound0).le
  change (explicitMantissaThreshold κ c0 : ℝ) ≤ mantissaRealBound κ c0+1 at hceil
  have hh := atom_height_requirement d B K κ c0 Y hmass
  have hwindow : logRatio a B*(mantissaRealBound κ c0+4) ≤ (cellH d Y : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hh)))
  nlinarith

/-- `thm:rate`, condition Q4: the actual finite local
word atom holds at every scale above the one displayed mass threshold.
-/
theorem optimizedData_local_atom_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) {K κ c0 : ℝ} (hK : 1 ≤ K) (hk : 2 ≤ κ) (hc : 0 < c0)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c0*(q:ℝ)^(-κ) ≤ |logRatio a B-(p:ℝ)/q|)
    (Y : ℕ) (hmass : atomMassThreshold d B K κ c0 ≤ lambda d Y) :
    let C := optimizedData d B K κ
    ∀ s : ℕ, ∀ w : C.Remainder Y s,
      ∀ word : JointWordAlphabet B (C.L Y) (C.D Y), ∀ e : C.PivotRecord Y,
        weightedEventMass (C.reference Y)
          {x | C.code (by omega : 0 < B) Y s w x = word ∧ C.pivotCounts Y s w x = e} ≤
        weightedEventMass (C.reference Y) {x | C.pivotCounts Y s w x = e} * exp (-C.score Y e) := by
  have har := atom_arithmetic_threshold d B K κ c0 Y hmass
  have hmu := (intensity_center_bounds d B Y har).2.2.1
  have hheight := atom_height_requirement d B K κ c0 Y hmass
  have hHreal : (8:ℝ) ≤ cellH d Y := (le_max_left _ _).trans hheight
  have hH : 8 ≤ cellH d Y := by exact_mod_cast hHreal
  have hreserve : 128*720*(log 2/2)^(-(6:ℝ)) ≤ (cellH d Y : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hheight))
  have hgap : log (10*d.growthConstant)/log (a:ℝ) ≤ (cellH d Y : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hheight)))
  exact selectedData_local_atom_at d hB K κ c0 hk hc htype Y (by linarith) hH
    (bottom_band_le_height d B hK Y hmass) (atom_read_length_test d hB K κ c0 Y hmass)
    (atom_target_test d hk Y (by omega)) (atom_reserve_test d hk Y (by omega) hreserve)
    (bottom_band_lower_test d hB hK Y hmass) (atom_gap_test d Y hgap)
    (atom_mantissa_window_test d hB K κ c0 Y hmass)

#print axioms optimizedData_local_atom_of_mass
end LambertDigits.Rates.Effective
