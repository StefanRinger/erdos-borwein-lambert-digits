import LambertDigits.Arithmetic.Model.Mertens
import LambertDigits.Arithmetic.Model.PoissonAtom
import Mathlib.Tactic.NormNum

/-!
# Explicit thresholds for the paper parameters

Paper: (3.33), `eq:arith-coupling`, and the sections on the enlarged
modulus and the upper remainder window. Every limit ranges over all
real output scales. This module uses the established Mertens limit form.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Arithmetic.Model.PaperParameter

theorem Y_le_N {Y : ℝ} (hY : 0 ≤ Y) : Y ≤ N Y := by
  have hD : (1 : ℝ) ≤ D Y := by exact_mod_cast (Nat.succ_le_of_lt (D_pos Y))
  calc
    Y = 1 * Y := by ring
    _ ≤ (D Y : ℝ) * Y := mul_le_mul_of_nonneg_right hD hY

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  exact h

/-- A coarse dilation bound sufficient for the logarithmic calculations. -/
theorem eventually_D_le_Y : ∀ᶠ Y : ℝ in atTop, (D Y : ℝ) ≤ Y := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), lambda_tendsto.eventually_gt_atTop 0,
    nu_tendsto.eventually_ge_atTop 1] with Y hY hlam hnu
  have hsq : Real.sqrt (nu Y) ≤ nu Y := Real.sqrt_le_self_iff.mpr (Or.inr hnu)
  have hnuLam : nu Y ≤ lambda Y := Real.log_le_self hlam.le
  have hlamLog : lambda Y ≤ Real.log Y := Real.log_le_self (Real.log_pos hY).le
  calc
    (D Y : ℝ) ≤ Real.exp (Real.sqrt (nu Y)) := Nat.floor_le (Real.exp_pos _).le
    _ ≤ Real.exp (Real.log Y) := Real.exp_le_exp.mpr (hsq.trans (hnuLam.trans hlamLog))
    _ = Y := Real.exp_log (by linarith)

/-- Enlarging to N=DY changes log log by only a bounded amount. -/
theorem eventually_log_log_N_bounds :
    ∀ᶠ Y : ℝ in atTop,
      lambda Y ≤ Real.log (Real.log (N Y)) ∧
      Real.log (Real.log (N Y)) ≤ lambda Y + Real.log 2 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_D_le_Y] with Y hY hD
  have hY0 : 0 < Y := by linarith
  have hNY := Y_le_N hY0.le
  have hN1 : 1 < N Y := hY.trans_le hNY
  have hNup : N Y ≤ Y ^ 2 := by
    calc
      N Y ≤ Y * Y := mul_le_mul_of_nonneg_right hD hY0.le
      _ = Y ^ 2 := by ring
  have hloglo : Real.log Y ≤ Real.log (N Y) := Real.log_le_log hY0 hNY
  have hlogup : Real.log (N Y) ≤ 2 * Real.log Y := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (N_pos hY0) hNup
  refine ⟨Real.log_le_log (Real.log_pos hY) hloglo, ?_⟩
  have h := Real.log_le_log (Real.log_pos hN1) hlogup
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hY).ne'] at h
  simpa only [lambda, add_comm] using h

/-- The upper middle window grows although the power exponent tends to zero. -/
theorem window_exponent_tendsto :
    Tendsto (fun Y => Real.log (N Y) / lambda Y ^ 4) atTop atTop := by
  have hlow := (Real.tendsto_exp_div_pow_atTop 4).comp lambda_tendsto
  apply tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
  have he : Real.exp (lambda Y) = Real.log Y := Real.exp_log (Real.log_pos hY)
  simp only [Function.comp_apply]
  rw [he]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by linarith) (Y_le_N (by linarith))) (by positivity)

theorem window_upper_tendsto : Tendsto windowUpper atTop atTop :=
  Real.tendsto_exp_atTop.comp window_exponent_tendsto

/-- The rounded lower endpoint eventually lies in the actual middle window. -/
theorem eventually_p_le_window_upper :
    ∀ᶠ Y : ℝ in atTop, (P Y : ℝ) ≤ windowUpper Y := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ),
    ((Real.tendsto_exp_div_pow_atTop 16).comp lambda_tendsto).eventually_ge_atTop 2]
    with Y hlam hY he
  have hlam0 : 0 < lambda Y := by linarith
  have hp12 : (1 : ℝ) ≤ lambda Y ^ 12 := one_le_pow₀ hlam
  have hP : (P Y : ℝ) ≤ 2 * lambda Y ^ 12 := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ lambda Y ^ 12 by positivity)
    change (P Y : ℝ) < lambda Y ^ 12 + 1 at hceil
    linarith
  have he16 : 2 * lambda Y ^ 16 ≤ Real.exp (lambda Y) :=
    (le_div_iff₀ (pow_pos hlam0 16)).mp he
  have he4 : 2 * lambda Y ^ 12 ≤ Real.exp (lambda Y) / lambda Y ^ 4 := by
    apply (le_div_iff₀ (pow_pos hlam0 4)).mpr
    calc
      (2 * lambda Y ^ 12) * lambda Y ^ 4 = 2 * lambda Y ^ 16 := by ring
      _ ≤ Real.exp (lambda Y) := he16
  have hlog : Real.exp (lambda Y) / lambda Y ^ 4 ≤
      Real.log (N Y) / lambda Y ^ 4 := by
    rw [show Real.exp (lambda Y) = Real.log Y from Real.exp_log (Real.log_pos hY)]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) (Y_le_N (by linarith))) (by positivity)
  have hexp : Real.log (N Y) / lambda Y ^ 4 ≤ windowUpper Y := by
    have h := Real.add_one_le_exp (Real.log (N Y) / lambda Y ^ 4)
    unfold windowUpper
    linarith
  exact hP.trans (he4.trans (hlog.trans hexp))

/-- The exact logarithmic identity for the middle window. -/
theorem log_log_window_upper {Y : ℝ} (hN : 1 < N Y) (hlam : 0 < lambda Y) :
    Real.log (Real.log (windowUpper Y)) =
      Real.log (Real.log (N Y)) - 4 * nu Y := by
  rw [windowUpper, Real.log_exp, Real.log_div (Real.log_pos hN).ne'
    (pow_ne_zero 4 hlam.ne'), Real.log_pow]
  simp only [Nat.cast_ofNat, nu]

/-- Coarse logarithmic bounds for the rounded lower prime endpoint. -/
theorem eventually_log_log_P_bounds :
    ∀ᶠ Y : ℝ in atTop,
      0 ≤ Real.log (Real.log (P Y : ℝ)) ∧
      Real.log (Real.log (P Y : ℝ)) ≤ 14 * nu Y := by
  have hPtop : Tendsto (fun Y => (P Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P_tendsto
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    hPtop.eventually_ge_atTop (Real.exp 1)] with Y hlam hnu hPlo
  have hlam0 : 0 < lambda Y := by linarith
  have hPpos : (0 : ℝ) < P Y := (Real.exp_pos 1).trans_le hPlo
  have hlogP1 : 1 ≤ Real.log (P Y : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hPlo
  have hp12 : (1 : ℝ) ≤ lambda Y ^ 12 := one_le_pow₀ hlam
  have hPup : (P Y : ℝ) ≤ 2 * lambda Y ^ 12 := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ lambda Y ^ 12 by positivity)
    change (P Y : ℝ) < lambda Y ^ 12 + 1 at hceil
    linarith
  have hlogPup := Real.log_le_log hPpos hPup
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 12 hlam0.ne'),
    Real.log_pow] at hlogPup
  change Real.log (P Y : ℝ) ≤ Real.log 2 + 12 * nu Y at hlogPup
  refine ⟨Real.log_nonneg hlogP1, ?_⟩
  have hll := Real.log_le_self (show 0 ≤ Real.log (P Y : ℝ) by linarith)
  have htwo := log_two_le_one
  linarith

/-- The concrete Poisson parameter satisfies μ=λ+O(ν), with fixed constant 20. -/
theorem eventually_poisson_mean_distance :
    ∀ᶠ Y : ℝ in atTop, |poissonMean Y - lambda Y| ≤ 20 * nu Y := by
  obtain ⟨X₀, _hX₀, hX⟩ := poisson_mean_mertens_threshold 1 (by norm_num)
  have hPtop : Tendsto (fun Y => (P Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P_tendsto
  filter_upwards [hPtop.eventually_ge_atTop X₀, eventually_p_le_window_upper,
    eventually_log_log_N_bounds, eventually_log_log_P_bounds,
    lambda_tendsto.eventually_gt_atTop 0, nu_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with Y hP horder hN hPlogs hlam hnu hY
  have hN1 : 1 < N Y := hY.trans_le (Y_le_N (by linarith))
  have hM := hX Y hP horder
  rw [log_log_window_upper hN1 hlam] at hM
  obtain ⟨hMlo, hMhi⟩ := abs_le.mp hM
  have htwo := log_two_le_one
  apply abs_le.mpr
  constructor <;> linarith [hN.1, hN.2, hPlogs.1, hPlogs.2]

/-- The distance estimate as an explicit threshold contract. -/
theorem poisson_mean_distance_threshold :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → |poissonMean Y - lambda Y| ≤ 20 * nu Y :=
  eventually_atTop.mp eventually_poisson_mean_distance

/-- The normalized mean intensity of the independent Poisson field. -/
theorem poisson_mean_div_lambda_tendsto :
    Tendsto (fun Y => poissonMean Y / lambda Y) atTop (𝓝 1) := by
  have hb : Tendsto (fun Y => 20 * (nu Y / lambda Y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using nu_div_lambda_tendsto.const_mul 20
  have hdom : ∀ᶠ Y : ℝ in atTop,
      |poissonMean Y / lambda Y - 1| ≤ 20 * (nu Y / lambda Y) := by
    filter_upwards [eventually_poisson_mean_distance, lambda_tendsto.eventually_gt_atTop 0]
      with Y hY hlam
    have heq : poissonMean Y / lambda Y - 1 =
        (poissonMean Y - lambda Y) / lambda Y := by field_simp
    rw [heq, abs_div, abs_of_pos hlam]
    calc
      |poissonMean Y - lambda Y| / lambda Y ≤ (20 * nu Y) / lambda Y :=
        div_le_div_of_nonneg_right hY hlam.le
      _ = 20 * (nu Y / lambda Y) := by ring
  have h := squeeze_zero' (Eventually.of_forall fun Y => abs_nonneg
    (poissonMean Y / lambda Y - 1)) hdom hb
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using h

theorem poisson_mean_tendsto : Tendsto poissonMean atTop atTop := by
  have hhalf : ∀ᶠ Y : ℝ in atTop, (1 / 2 : ℝ) ≤ poissonMean Y / lambda Y :=
    poisson_mean_div_lambda_tendsto.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hlow : ∀ᶠ Y : ℝ in atTop, lambda Y / 2 ≤ poissonMean Y := by
    filter_upwards [hhalf, lambda_tendsto.eventually_gt_atTop 0] with Y hh hlam
    have h := (le_div_iff₀ hlam).mp hh
    linarith
  apply tendsto_atTop_mono' atTop hlow
  exact Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) lambda_tendsto

/-- The largest atom of the concrete paper Poisson field becomes arbitrarily small. -/
theorem poisson_mean_atom_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ k : ℕ, poissonMass (poissonMean Y) k ≤ ε :=
  poisson_atom_threshold poissonMean poisson_mean_tendsto ε hε

theorem eventually_window_upper_le_n :
    ∀ᶠ Y : ℝ in atTop, windowUpper Y ≤ N Y := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, N_tendsto.eventually_gt_atTop 1]
    with Y hlam hN
  have hlam0 : 0 < lambda Y := by linarith
  have hlog : 0 ≤ Real.log (N Y) := (Real.log_pos hN).le
  have hp : (1 : ℝ) ≤ lambda Y ^ 4 := one_le_pow₀ hlam
  have hdiv : Real.log (N Y) / lambda Y ^ 4 ≤ Real.log (N Y) := by
    apply (div_le_iff₀ (pow_pos hlam0 4)).mpr
    calc
      Real.log (N Y) = Real.log (N Y) * 1 := by ring
      _ ≤ Real.log (N Y) * lambda Y ^ 4 := mul_le_mul_of_nonneg_left hp hlog
  simpa only [windowUpper, Real.exp_log (by linarith : 0 < N Y)] using
    Real.exp_le_exp.mpr hdiv

/-- The upper remainder reads only primes above the middle window.
Its reciprocal-sum mean is 4ν+O(1), here with error at most 2. -/
theorem eventually_remainder_prime_window_distance :
    ∀ᶠ Y : ℝ in atTop,
      |primeWindow (windowUpper Y) (3 * N Y) - 4 * nu Y| ≤ 2 := by
  obtain ⟨X₀, _hX₀, hX⟩ := mertens_window_threshold 1 (by norm_num)
  filter_upwards [window_upper_tendsto.eventually_ge_atTop X₀, eventually_window_upper_le_n,
    N_tendsto.eventually_ge_atTop 3, lambda_tendsto.eventually_gt_atTop 0]
    with Y hWindowRange hWindowRangeN hN hlam
  have hN0 : 0 < N Y := by linarith
  have hN1 : 1 < N Y := by linarith
  have h3N : 0 < 3 * N Y := by positivity
  have horder : windowUpper Y ≤ 3 * N Y := by linarith
  have hM := hX (windowUpper Y) (3 * N Y) hWindowRange horder
  rw [log_log_window_upper hN1 hlam] at hM
  have hlo : Real.log (Real.log (N Y)) ≤ Real.log (Real.log (3 * N Y)) := by
    apply Real.log_le_log (Real.log_pos hN1)
    exact Real.log_le_log hN0 (by linarith)
  have hlog3 : Real.log 3 ≤ Real.log (N Y) := Real.log_le_log (by norm_num) hN
  have hlogup : Real.log (3 * N Y) ≤ 2 * Real.log (N Y) := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hN0.ne']
    linarith
  have hup : Real.log (Real.log (3 * N Y)) ≤
      Real.log (Real.log (N Y)) + Real.log 2 := by
    have h := Real.log_le_log (Real.log_pos (by linarith : 1 < 3 * N Y)) hlogup
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hN1).ne'] at h
    simpa only [add_comm] using h
  obtain ⟨hMlo, hMhi⟩ := abs_le.mp hM
  have htwo := log_two_le_one
  apply abs_le.mpr
  constructor <;> linarith

theorem remainder_prime_window_distance_threshold :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      |primeWindow (windowUpper Y) (3 * N Y) - 4 * nu Y| ≤ 2 :=
  eventually_atTop.mp eventually_remainder_prime_window_distance

theorem remainder_prime_window_threshold :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      primeWindow (windowUpper Y) (3 * N Y) ≤ 6 * nu Y := by
  apply eventually_atTop.mp
  filter_upwards [eventually_remainder_prime_window_distance, nu_tendsto.eventually_ge_atTop 1]
    with Y hrest hnu
  have h := (abs_le.mp hrest).2
  linarith

#print axioms poisson_mean_distance_threshold
#print axioms poisson_mean_tendsto
#print axioms poisson_mean_atom_threshold
#print axioms remainder_prime_window_distance_threshold

end LambertDigits.Arithmetic.Model.PaperParameter
