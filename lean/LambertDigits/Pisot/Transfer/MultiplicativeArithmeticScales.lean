import LambertDigits.Pisot.Transfer.ActiveModelParameter

/-! # Literal scales and the signed bilateral window for Theorem

The existing Section scales are reused. The only new length is the
common bilateral cut, with its fixed fractional moment exponent eta.
-/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer.MultiplicativeReal

abbrev multiplicativeLambda := LambertDigits.Arithmetic.Model.PaperParameter.lambda
abbrev multiplicativeNu := LambertDigits.Arithmetic.Model.PaperParameter.nu
abbrev multiplicativeD := LambertDigits.Arithmetic.Model.PaperParameter.D
abbrev multiplicativeN := LambertDigits.Arithmetic.Model.PaperParameter.N
abbrev multiplicativeEll := LambertDigits.Arithmetic.Model.PaperParameter.ell

def multiplicativeH (eta c Y : ℝ) : ℕ :=
  ⌈4 * multiplicativeLambda Y / (eta * c)⌉₊

def multiplicativeLPrime (eta c Y : ℝ) : ℕ :=
  multiplicativeEll Y + multiplicativeH eta c Y

def multiplicativeShifts (eta c Y : ℝ) : Finset ℤ :=
  Icc (-(((multiplicativeH eta c Y + 1) * multiplicativeD Y : ℕ) : ℤ))
    (((multiplicativeD Y * (multiplicativeEll Y + multiplicativeH eta c Y + 1) : ℕ) : ℤ))

def multiplicativeFullWindow (Y : ℝ) : Finset ℕ :=
  ⌊multiplicativeN Y ^ ((multiplicativeLambda Y ^ (4 : ℕ))⁻¹)⌋₊.primesLE.filter
    (fun p : ℕ => multiplicativeLambda Y ^ (12 : ℕ) < (p : ℝ))

theorem multiplicative_h_div_lambda_tendsto {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    Tendsto (fun Y => (multiplicativeH eta c Y : ℝ) / multiplicativeLambda Y)
      atTop (𝓝 (4 / (eta * c))) := by
  apply LambertDigits.Foundations.Entropy.natCeil_rate LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto
  · apply tendsto_const_nhds.congr'
    filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_gt_atTop 0]
      with Y hY
    field_simp
  · filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 0]
      with Y hY
    positivity

theorem multiplicative_h_div_ell_tendsto {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    Tendsto (fun Y => (multiplicativeH eta c Y : ℝ) / multiplicativeEll Y)
      atTop (𝓝 0) := by
  have h := ((multiplicative_h_div_lambda_tendsto heta hc).mul
    (tendsto_inv_atTop_zero.comp LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto)).div
      LambertDigits.Arithmetic.Model.PaperParameter.ell_div_lambda_sq_tendsto (by norm_num : (1 : ℝ) ≠ 0)
  simp only [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_gt_atTop 0,
    LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_gt_atTop 0] with Y hl he
  have he0 : (multiplicativeEll Y : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  change ((multiplicativeH eta c Y : ℝ) / multiplicativeLambda Y * (multiplicativeLambda Y)⁻¹) /
    ((multiplicativeEll Y : ℝ) / multiplicativeLambda Y ^ 2) =
      (multiplicativeH eta c Y : ℝ) / multiplicativeEll Y
  field_simp

theorem multiplicative_l_prime_div_ell_tendsto {eta c : ℝ}
    (heta : 0 < eta) (hc : 0 < c) :
    Tendsto (fun Y => (multiplicativeLPrime eta c Y : ℝ) / multiplicativeEll Y)
      atTop (𝓝 1) := by
  have h := (multiplicative_h_div_ell_tendsto heta hc).const_add 1
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_gt_atTop 0]
    with Y he
  have he0 : (multiplicativeEll Y : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  simp only [multiplicativeLPrime, Nat.cast_add]
  field_simp

theorem multiplicative_h_tendsto {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    Tendsto (multiplicativeH eta c) atTop atTop := by
  apply tendsto_nat_ceil_atTop.comp
  have hh := LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.const_mul_atTop
    (show 0 < 4 / (eta * c) by positivity)
  convert hh using 1
  funext Y
  ring

theorem multiplicative_read_length_div_lambda_sq_tendsto {eta c : ℝ}
    (heta : 0 < eta) (hc : 0 < c) :
    Tendsto (fun Y => ((multiplicativeEll Y + 2 * multiplicativeH eta c Y + 2 : ℕ) : ℝ) /
      multiplicativeLambda Y ^ (2 : ℕ)) atTop (𝓝 1) := by
  have hi := tendsto_inv_atTop_zero.comp LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto
  have hH := (multiplicative_h_div_lambda_tendsto heta hc).mul hi
  have hh := LambertDigits.Arithmetic.Model.PaperParameter.ell_div_lambda_sq_tendsto.add
    ((hH.const_mul 2).add ((hi.mul hi).const_mul 2))
  norm_num only [mul_zero, zero_add, add_zero] at hh
  apply hh.congr'
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_gt_atTop 0]
    with Y hY
  change (multiplicativeEll Y : ℝ) / multiplicativeLambda Y ^ 2 +
    (2 * ((multiplicativeH eta c Y : ℝ) / multiplicativeLambda Y * (multiplicativeLambda Y)⁻¹) +
      2 * ((multiplicativeLambda Y)⁻¹ * (multiplicativeLambda Y)⁻¹)) = _
  push_cast
  field_simp
  ring

theorem eventually_multiplicative_read_length {eta c : ℝ}
    (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop,
      ((multiplicativeEll Y + 2 * multiplicativeH eta c Y + 2 : ℕ) : ℝ) ≤
        2 * multiplicativeLambda Y ^ (2 : ℕ) := by
  filter_upwards [(multiplicative_read_length_div_lambda_sq_tendsto heta hc).eventually_le_const
    (by norm_num : (1 : ℝ) < 2),
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_gt_atTop 0] with Y hY hl
  exact (div_le_iff₀ (sq_pos_of_pos hl)).mp hY

theorem multiplicative_shifts_card (eta c Y : ℝ) :
    (multiplicativeShifts eta c Y).card =
      multiplicativeD Y * (multiplicativeEll Y + 2 * multiplicativeH eta c Y + 2) + 1 := by
  rw [multiplicativeShifts, Int.card_Icc]
  have heq : (((multiplicativeD Y *
      (multiplicativeEll Y + multiplicativeH eta c Y + 1) : ℕ) : ℤ) + 1 -
      -(((multiplicativeH eta c Y + 1) * multiplicativeD Y : ℕ) : ℤ)) =
      ((multiplicativeD Y * (multiplicativeEll Y + 2 * multiplicativeH eta c Y + 2) + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq, Int.toNat_natCast]

theorem multiplicative_shifts_diameter (eta c Y : ℝ)
    {t u : ℤ} (ht : t ∈ multiplicativeShifts eta c Y)
    (hu : u ∈ multiplicativeShifts eta c Y) :
    |(t : ℝ) - u| ≤ (multiplicativeD Y : ℝ) *
      ((multiplicativeEll Y : ℝ) + 2 * multiplicativeH eta c Y + 2) := by
  obtain ⟨htl, htu⟩ := mem_Icc.mp ht
  obtain ⟨hul, huu⟩ := mem_Icc.mp hu
  have htl' : -(((multiplicativeH eta c Y : ℝ) + 1) * multiplicativeD Y) ≤ t := by
    exact_mod_cast htl
  have htu' : (t : ℝ) ≤ (multiplicativeD Y : ℝ) *
      ((multiplicativeEll Y : ℝ) + multiplicativeH eta c Y + 1) := by exact_mod_cast htu
  have hul' : -(((multiplicativeH eta c Y : ℝ) + 1) * multiplicativeD Y) ≤ u := by
    exact_mod_cast hul
  have huu' : (u : ℝ) ≤ (multiplicativeD Y : ℝ) *
      ((multiplicativeEll Y : ℝ) + multiplicativeH eta c Y + 1) := by exact_mod_cast huu
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem multiplicative_shifts_zero_mem (eta c Y : ℝ) :
    (0 : ℤ) ∈ multiplicativeShifts eta c Y := by
  apply mem_Icc.mpr
  constructor <;> omega

theorem eventually_multiplicative_shifts_card {eta c : ℝ}
    (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop,
      ((multiplicativeShifts eta c Y).card : ℝ) ≤ multiplicativeLambda Y ^ (3 : ℕ) := by
  filter_upwards [eventually_multiplicative_read_length heta hc,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 2,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 16] with Y hlen hl hn
  have hD := LambertDigits.Arithmetic.Model.PaperParameter.D_le_quarter_lambda (by linarith : 0 < multiplicativeLambda Y) hn
  have hmul := mul_le_mul hD hlen (by positivity)
    (by positivity : 0 ≤ multiplicativeLambda Y / 4)
  rw [multiplicative_shifts_card]
  push_cast at hmul ⊢
  nlinarith [sq_nonneg (multiplicativeLambda Y - 2)]

theorem eventually_multiplicative_shifts_diameter {eta c : ℝ}
    (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop, ∀ t ∈ multiplicativeShifts eta c Y,
      ∀ u ∈ multiplicativeShifts eta c Y,
        |(t : ℝ) - u| < multiplicativeLambda Y ^ (12 : ℕ) := by
  filter_upwards [eventually_multiplicative_shifts_card heta hc,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_gt_atTop 1]
    with Y hcard hl t ht u hu
  have hdiam := multiplicative_shifts_diameter eta c Y ht hu
  have hdiamcard : |(t : ℝ) - u| ≤ ((multiplicativeShifts eta c Y).card : ℝ) := by
    rw [multiplicative_shifts_card]
    push_cast
    linarith
  exact (hdiamcard.trans hcard).trans_lt (pow_lt_pow_right₀ hl (by decide : 3 < 12))

#print axioms multiplicative_h_div_ell_tendsto
#print axioms eventually_multiplicative_shifts_card

end LambertDigits.Pisot.Transfer.MultiplicativeReal

namespace LambertDigits.Pisot.Transfer

abbrev multiplicativeLambda (Y : ℕ) : ℝ := MultiplicativeReal.multiplicativeLambda Y
abbrev multiplicativeNu (Y : ℕ) : ℝ := MultiplicativeReal.multiplicativeNu Y
abbrev multiplicativeD (Y : ℕ) : ℕ := MultiplicativeReal.multiplicativeD Y
def multiplicativeN (Y : ℕ) : ℕ := multiplicativeD Y * Y
abbrev multiplicativeEll (Y : ℕ) : ℕ := MultiplicativeReal.multiplicativeEll Y
abbrev multiplicativeH (eta c : ℝ) (Y : ℕ) : ℕ :=
  MultiplicativeReal.multiplicativeH eta c Y
abbrev multiplicativeLPrime (eta c : ℝ) (Y : ℕ) : ℕ :=
  MultiplicativeReal.multiplicativeLPrime eta c Y
abbrev multiplicativeShifts (eta c : ℝ) (Y : ℕ) : Finset ℤ :=
  MultiplicativeReal.multiplicativeShifts eta c Y
abbrev multiplicativeFullWindow (Y : ℕ) : Finset ℕ :=
  MultiplicativeReal.multiplicativeFullWindow Y

theorem multiplicative_n_cast (Y : ℕ) :
    (multiplicativeN Y : ℝ) = LambertDigits.Arithmetic.Model.PaperParameter.N Y := by
  simp only [multiplicativeN, Nat.cast_mul, LambertDigits.Arithmetic.Model.PaperParameter.N]

theorem multiplicative_lambda_tendsto : Tendsto multiplicativeLambda atTop atTop :=
  LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.comp tendsto_natCast_atTop_atTop

theorem multiplicative_nu_tendsto : Tendsto multiplicativeNu atTop atTop :=
  LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.comp tendsto_natCast_atTop_atTop

theorem multiplicative_d_tendsto : Tendsto multiplicativeD atTop atTop :=
  LambertDigits.Arithmetic.Model.PaperParameter.D_tendsto.comp tendsto_natCast_atTop_atTop

theorem multiplicative_ell_tendsto : Tendsto multiplicativeEll atTop atTop :=
  LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.comp tendsto_natCast_atTop_atTop

theorem multiplicative_n_tendsto : Tendsto (fun Y => (multiplicativeN Y : ℝ)) atTop atTop := by
  simpa only [multiplicative_n_cast, Function.comp_def] using
    LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop)

theorem multiplicative_h_div_lambda_tendsto {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    Tendsto (fun Y => (multiplicativeH eta c Y : ℝ) / multiplicativeLambda Y)
      atTop (𝓝 (4 / (eta * c))) :=
  (MultiplicativeReal.multiplicative_h_div_lambda_tendsto heta hc).comp tendsto_natCast_atTop_atTop

theorem multiplicative_h_div_ell_tendsto {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    Tendsto (fun Y => (multiplicativeH eta c Y : ℝ) / multiplicativeEll Y)
      atTop (𝓝 0) :=
  (MultiplicativeReal.multiplicative_h_div_ell_tendsto heta hc).comp tendsto_natCast_atTop_atTop

theorem multiplicative_l_prime_div_ell_tendsto {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    Tendsto (fun Y => (multiplicativeLPrime eta c Y : ℝ) / multiplicativeEll Y)
      atTop (𝓝 1) :=
  (MultiplicativeReal.multiplicative_l_prime_div_ell_tendsto heta hc).comp tendsto_natCast_atTop_atTop

theorem multiplicative_shifts_card (eta c : ℝ) (Y : ℕ) :
    (multiplicativeShifts eta c Y).card =
      multiplicativeD Y * (multiplicativeEll Y + 2 * multiplicativeH eta c Y + 2) + 1 :=
  MultiplicativeReal.multiplicative_shifts_card eta c Y

theorem multiplicative_shifts_zero_mem (eta c : ℝ) (Y : ℕ) :
    (0 : ℤ) ∈ multiplicativeShifts eta c Y :=
  MultiplicativeReal.multiplicative_shifts_zero_mem eta c Y

theorem eventually_multiplicative_read_length {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop,
      ((multiplicativeEll Y + 2 * multiplicativeH eta c Y + 2 : ℕ) : ℝ) ≤
        2 * multiplicativeLambda Y ^ (2 : ℕ) :=
  tendsto_natCast_atTop_atTop.eventually
    (MultiplicativeReal.eventually_multiplicative_read_length heta hc)

theorem eventually_multiplicative_shifts_card {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop,
      ((multiplicativeShifts eta c Y).card : ℝ) ≤ multiplicativeLambda Y ^ (3 : ℕ) :=
  tendsto_natCast_atTop_atTop.eventually
    (MultiplicativeReal.eventually_multiplicative_shifts_card heta hc)

theorem eventually_multiplicative_shifts_diameter {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, ∀ t ∈ multiplicativeShifts eta c Y,
      ∀ u ∈ multiplicativeShifts eta c Y,
        |(t : ℝ) - u| < multiplicativeLambda Y ^ (12 : ℕ) :=
  tendsto_natCast_atTop_atTop.eventually
    (MultiplicativeReal.eventually_multiplicative_shifts_diameter heta hc)

end LambertDigits.Pisot.Transfer
