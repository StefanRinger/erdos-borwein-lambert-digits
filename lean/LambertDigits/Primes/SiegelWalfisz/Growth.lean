import LambertDigits.Primes.SiegelWalfisz.CharacterSums
import LambertDigits.Primes.SiegelWalfisz.MellinKernel
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightLGrowth

/-! # L and L' for nonprincipal characters on the right strip

Original Mathlib revision: 0df444a360eaa60ab8c11dca51a86af692955474.

The existing periodic Mellin continuation is used with mean zero.
The identity theorem is applied on the whole half-plane Re(s)>0,
so s=1 is also covered. The two absolute majorants are x^-2 and
log(x)x^-2; both integrals on (1,infinity) are one.
Neither zero-freeness nor a prime-number theorem is used here.
-/

set_option autoImplicit false

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace LambertDigits.Primes.SiegelWalfisz

/-- For a nonprincipal character, the pole-free Mellin representation is valid also at s=1. -/
theorem LFunction_eq_mul_mellinRest {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = s * mellin (LambertDigits.PrimeInputs.charSumsRemainder χ) (-s) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hopen : IsOpen U := isOpen_Ioi.preimage Complex.continuous_re
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hL : AnalyticOnNhd ℂ χ.LFunction U := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z _hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)).differentiableWithinAt
  have hM : AnalyticOnNhd ℂ
      (fun z : ℂ => z * mellin (LambertDigits.PrimeInputs.charSumsRemainder χ) (-z)) U := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    exact (differentiableAt_id.mul
      (LambertDigits.PrimeInputs.differentiable_at_mellin_char_sums_remainder hq χ hz)).differentiableWithinAt
  have heq : χ.LFunction =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => z * mellin (LambertDigits.PrimeInputs.charSumsRemainder χ) (-z)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : 1 < (2 : ℂ).re)] with z hz
    simpa only [LambertDigits.PrimeInputs.lAbelExtension, char_mean_eq_zero χ hχ,
      zero_mul, zero_div, zero_add] using
      LambertDigits.PrimeInputs.l_function_eq_l_abel_extension_of_one_lt_re hq χ hz
  exact (hL.eqOn_of_preconnected_of_eventuallyEq hM hpre
    (show (2 : ℂ) ∈ U by norm_num [U]) heq) hs

theorem hasDerivAt_mellinRest_neg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ => mellin (LambertDigits.PrimeInputs.charSumsRemainder χ) (-z))
      (-mellin (fun x : ℝ => Real.log x • LambertDigits.PrimeInputs.charSumsRemainder χ x) (-s)) s := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h := mellin_hasDerivAt_of_isBigO_rpow
    (LambertDigits.PrimeInputs.locally_integrable_on_char_sums_remainder hq χ)
    (LambertDigits.PrimeInputs.char_sums_remainder_is_big_o_top hq χ) (s := -s)
    (by simpa only [Complex.neg_re] using neg_neg_of_pos hs)
    (LambertDigits.PrimeInputs.char_sums_remainder_is_big_o_zero χ (-s.re - 1))
    (by simp only [Complex.neg_re]; linarith)
  simpa only [Function.comp_def, mul_neg, mul_one] using
    h.2.comp s (hasDerivAt_id s).neg

theorem hasDerivAt_LFunction_mellinRest {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt χ.LFunction
      (mellin (LambertDigits.PrimeInputs.charSumsRemainder χ) (-s) -
        s * mellin (fun x : ℝ => Real.log x • LambertDigits.PrimeInputs.charSumsRemainder χ x) (-s)) s := by
  have hG : HasDerivAt
      (fun z : ℂ => z * mellin (LambertDigits.PrimeInputs.charSumsRemainder χ) (-z))
      (mellin (LambertDigits.PrimeInputs.charSumsRemainder χ) (-s) -
        s * mellin (fun x : ℝ => Real.log x • LambertDigits.PrimeInputs.charSumsRemainder χ x) (-s)) s := by
    exact ((hasDerivAt_id s).mul (hasDerivAt_mellinRest_neg χ hs)).congr_deriv (by
      simp only [id_eq]
      ring)
  apply hG.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  exact LFunction_eq_mul_mellinRest χ hχ hz

theorem norm_mellinRest_le_q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖mellin (LambertDigits.PrimeInputs.charSumsRemainder χ) (-s)‖ ≤ (q : ℝ) := by
  rw [LambertDigits.PrimeInputs.mellin_char_sums_remainder_eq_integral]
  simp only [char_mean_eq_zero χ hχ, mul_zero, sub_zero]
  have hi : IntegrableOn (fun x : ℝ => (q : ℝ) * (1 / x ^ (2 : ℕ)))
      (Ioi (1 : ℝ)) := integrableOn_Ioi_inv_sq.const_mul _
  calc
    _ ≤ ∫ x : ℝ in Ioi (1 : ℝ), (q : ℝ) * (1 / x ^ (2 : ℕ)) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      calc
        _ ≤ x ^ (-s.re - 1) * (q : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_charPartialSum_le_q χ hχ x)
            (Real.rpow_nonneg hx0.le _)
        _ = (q : ℝ) * x ^ (-s.re - 1) := mul_comm _ _
        _ ≤ (q : ℝ) * (1 / x ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left (mellinKernel_le_inv_sq hx.le hs) (Nat.cast_nonneg q)
    _ = (q : ℝ) := by rw [integral_const_mul, integral_Ioi_inv_sq, mul_one]

private theorem mellin_logRest_eq_integral {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (fun x : ℝ => Real.log x • LambertDigits.PrimeInputs.charSumsRemainder χ x) (-s) =
      ∫ x : ℝ in Ioi (1 : ℝ),
        (x : ℂ) ^ (-s - 1) • (Real.log x • LambertDigits.PrimeInputs.charSumsRemainder χ x) := by
  have hf : (fun x : ℝ =>
      (x : ℂ) ^ (-s - 1) • (Real.log x • LambertDigits.PrimeInputs.charSumsRemainder χ x)) =
      (Ioi (1 : ℝ)).indicator (fun x : ℝ =>
        (x : ℂ) ^ (-s - 1) • (Real.log x • LambertDigits.PrimeInputs.charSumsRemainder χ x)) := by
    funext x
    by_cases hx : 1 < x <;> simp [LambertDigits.PrimeInputs.charSumsRemainder, Set.indicator, hx]
  rw [mellin]
  conv_lhs => rw [hf, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]

theorem norm_mellin_logRest_le_q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖mellin (fun x : ℝ => Real.log x • LambertDigits.PrimeInputs.charSumsRemainder χ x) (-s)‖ ≤ (q : ℝ) := by
  rw [mellin_logRest_eq_integral]
  have hi : IntegrableOn (fun x : ℝ => (q : ℝ) * (Real.log x / x ^ (2 : ℕ)))
      (Ioi (1 : ℝ)) := integrableOn_Ioi_log_div_sq.const_mul _
  calc
    _ ≤ ∫ x : ℝ in Ioi (1 : ℝ), (q : ℝ) * (Real.log x / x ^ (2 : ℕ)) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hlx : 0 ≤ Real.log x := Real.log_nonneg hx.le
      rw [norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        Real.norm_eq_abs, abs_of_nonneg hlx]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      calc
        _ ≤ x ^ (-s.re - 1) * (Real.log x * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_char_sums_remainder_le_q χ hχ x) hlx)
            (Real.rpow_nonneg hx0.le _)
        _ = (q : ℝ) * (Real.log x * x ^ (-s.re - 1)) := by ring
        _ ≤ (q : ℝ) * (Real.log x / x ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left (log_mellinKernel_le_log_div_sq hx.le hs)
            (Nat.cast_nonneg q)
    _ = (q : ℝ) := by rw [integral_const_mul, integral_Ioi_log_div_sq, mul_one]

theorem norm_complexPoint_le {σ τ : ℝ} (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2) :
    ‖complexPoint σ τ‖ ≤ |τ| + 2 := by
  have h := Complex.norm_le_abs_re_add_abs_im (complexPoint σ τ)
  have hre : (complexPoint σ τ).re = σ := by simp [complexPoint]
  have him : (complexPoint σ τ).im = τ := by simp [complexPoint]
  rw [hre, him, abs_of_nonneg hσ0] at h
  linarith

/-- The two strip bounds with the constants specified in the contract. -/
theorem non_principal_character_growth : nonPrincipalCharacterGrowth := by
  intro q _hq χ hχ σ τ hσ1 hσ2
  let s : ℂ := complexPoint σ τ
  have hs : 1 ≤ s.re := by simpa [s, complexPoint] using hσ1
  have hs0 : 0 < s.re := zero_lt_one.trans_le hs
  have hsnorm : ‖s‖ ≤ |τ| + 2 := norm_complexPoint_le (zero_le_one.trans hσ1) hσ2
  have hM := norm_mellinRest_le_q χ hχ hs
  have hD := norm_mellin_logRest_le_q χ hχ hs
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  constructor
  · change ‖χ.LFunction s‖ ≤ _
    rw [LFunction_eq_mul_mellinRest χ hχ hs0, norm_mul]
    calc
      _ ≤ ‖s‖ * (q : ℝ) := mul_le_mul_of_nonneg_left hM (norm_nonneg s)
      _ ≤ (|τ| + 2) * (q : ℝ) := mul_le_mul_of_nonneg_right hsnorm hq0
      _ = _ := mul_comm _ _
  · change ‖deriv χ.LFunction s‖ ≤ _
    rw [(hasDerivAt_LFunction_mellinRest χ hχ hs0).deriv]
    calc
      _ ≤ ‖mellin (LambertDigits.PrimeInputs.charSumsRemainder χ) (-s)‖ +
          ‖s * mellin (fun x : ℝ => Real.log x • LambertDigits.PrimeInputs.charSumsRemainder χ x) (-s)‖ :=
        norm_sub_le _ _
      _ ≤ (q : ℝ) + ‖s‖ * (q : ℝ) := by
        rw [norm_mul]
        exact add_le_add hM (mul_le_mul_of_nonneg_left hD (norm_nonneg s))
      _ ≤ (q : ℝ) + (|τ| + 2) * (q : ℝ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hsnorm hq0)
      _ ≤ 2 * (q : ℝ) * (|τ| + 2) := by
        nlinarith [mul_nonneg hq0 (abs_nonneg τ)]

#print axioms LFunction_eq_mul_mellinRest
#print axioms hasDerivAt_LFunction_mellinRest
#print axioms non_principal_character_growth

end LambertDigits.Primes.SiegelWalfisz
