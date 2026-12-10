import LambertDigits.Arithmetic.Model.Parameter
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Size and divisibility reserve of the initial modulus

Paper: (3.33) and Proposition, preparation of the arithmetic array.
The bounds are deliberately coarse; all statements follow from the
concrete parameters and require neither the Poisson model nor divisor density.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Arithmetic.Model.PaperParameter

theorem P_le_two_lambda_pow {Y : ℝ} (hlam : 1 ≤ lambda Y) :
    (P Y : ℝ) ≤ 2 * lambda Y ^ 12 := by
  have hp : (1 : ℝ) ≤ lambda Y ^ 12 := one_le_pow₀ hlam
  have hc := Nat.ceil_lt_add_one (show 0 ≤ lambda Y ^ 12 by positivity)
  change (P Y : ℝ) < lambda Y ^ 12 + 1 at hc
  linarith

theorem log_P_le_thirteen_nu {Y : ℝ} (hlam : 1 ≤ lambda Y) (hnu : 1 ≤ nu Y) :
    Real.log (P Y : ℝ) ≤ 13 * nu Y := by
  have hlam0 : 0 < lambda Y := by linarith
  have hP1 : (1 : ℝ) ≤ P Y :=
    (one_le_pow₀ hlam).trans (Nat.le_ceil (lambda Y ^ 12))
  have h := Real.log_le_log (by linarith : (0 : ℝ) < P Y)
    (P_le_two_lambda_pow hlam)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 12 hlam0.ne'),
    Real.log_pow] at h
  have ht : Real.log 2 ≤ 1 := by
    have ht' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at ht'
    exact ht'
  change Real.log (P Y : ℝ) ≤ Real.log 2 + 12 * nu Y at h
  linarith

theorem log_Q_eq (Y : ℝ) :
    Real.log (Q Y : ℝ) =
      ∑ p ∈ (P Y).primesLE, (exponentQ Y p : ℝ) * Real.log p := by
  simp only [Q, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod]
  · simp only [Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero)

theorem exponentQ_log_le {Y : ℝ} (hnu : 0 ≤ nu Y) {p : ℕ} (hp : p.Prime) :
    (exponentQ Y p : ℝ) * Real.log p ≤ 30 * nu Y + Real.log p := by
  have hlog : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have hc := Nat.ceil_lt_add_one (div_nonneg (by positivity : 0 ≤ 30 * nu Y) hlog.le)
  change (exponentQ Y p : ℝ) < 30 * nu Y / Real.log p + 1 at hc
  calc
    (exponentQ Y p : ℝ) * Real.log p ≤
        (30 * nu Y / Real.log p + 1) * Real.log p :=
      mul_le_mul_of_nonneg_right hc.le hlog.le
    _ = 30 * nu Y + Real.log p := by field_simp [hlog.ne']

/-- An elementary bound stronger than the required statement Q=N^{o(1)}. -/
theorem log_Q_le {Y : ℝ} (hlam : 1 ≤ lambda Y) (hnu : 1 ≤ nu Y) :
    Real.log (Q Y : ℝ) ≤ 86 * lambda Y ^ 13 := by
  have hlam0 : 0 < lambda Y := by linarith
  have hnu0 : 0 ≤ nu Y := by linarith
  have hlogP := log_P_le_thirteen_nu hlam hnu
  have hcard : (P Y).primesLE.card ≤ P Y := by
    rw [Nat.primesLE_eq_filter_Ioc_zero]
    calc
      ((Ioc 0 (P Y)).filter Nat.Prime).card ≤ (Ioc 0 (P Y)).card :=
        Finset.card_filter_le _ _
      _ = P Y := by simp
  have hsum : Real.log (Q Y : ℝ) ≤ ((P Y).primesLE.card : ℝ) * (43 * nu Y) := by
    rw [log_Q_eq]
    calc
      (∑ p ∈ (P Y).primesLE, (exponentQ Y p : ℝ) * Real.log p) ≤
          ∑ _p ∈ (P Y).primesLE, 43 * nu Y := by
        apply Finset.sum_le_sum
        intro p hp
        have hprime := Nat.prime_of_mem_primesLE hp
        have hplog : Real.log (p : ℝ) ≤ Real.log (P Y : ℝ) :=
          Real.log_le_log (by exact_mod_cast hprime.pos)
            (by exact_mod_cast Nat.le_of_mem_primesLE hp)
        have he := exponentQ_log_le hnu0 hprime
        linarith
      _ = ((P Y).primesLE.card : ℝ) * (43 * nu Y) := by simp
  have hnuLam : nu Y ≤ lambda Y := Real.log_le_self hlam0.le
  calc
    Real.log (Q Y : ℝ) ≤ ((P Y).primesLE.card : ℝ) * (43 * nu Y) := hsum
    _ ≤ (P Y : ℝ) * (43 * nu Y) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ (2 * lambda Y ^ 12) * (43 * nu Y) :=
      mul_le_mul_of_nonneg_right (P_le_two_lambda_pow hlam) (by positivity)
    _ = (86 * lambda Y ^ 12) * nu Y := by ring
    _ ≤ (86 * lambda Y ^ 12) * lambda Y :=
      mul_le_mul_of_nonneg_left hnuLam (by positivity)
    _ = 86 * lambda Y ^ 13 := by ring

theorem eventually_log_Q_le_half_log_Y :
    ∀ᶠ Y : ℝ in atTop, Real.log (Q Y : ℝ) ≤ Real.log Y / 2 := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ),
    ((Real.tendsto_exp_div_pow_atTop 13).comp lambda_tendsto).eventually_ge_atTop 172]
    with Y hlam hnu hY he
  have hlam0 : 0 < lambda Y := by linarith
  have hpow : 172 * lambda Y ^ 13 ≤ Real.exp (lambda Y) :=
    (le_div_iff₀ (pow_pos hlam0 13)).mp he
  rw [show Real.exp (lambda Y) = Real.log Y from Real.exp_log (Real.log_pos hY)] at hpow
  have hQ := log_Q_le hlam hnu
  linarith

/-- The enlarged modulus is negligible compared with the sample scale. -/
theorem Q_div_N_tendsto :
    Tendsto (fun Y => (Q Y : ℝ) / N Y) atTop (𝓝 0) := by
  have hlog : Tendsto (fun Y : ℝ => Real.log Y / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) Real.tendsto_log_atTop
  have hbound : Tendsto (fun Y : ℝ => Real.exp (-(Real.log Y / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlog
  apply squeeze_zero' ?_ ?_ hbound
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (Nat.cast_nonneg _) (N_pos hY).le
  · filter_upwards [eventually_log_Q_le_half_log_Y, eventually_gt_atTop (0 : ℝ)]
      with Y hQ hY
    have hD : (1 : ℝ) ≤ D Y := by exact_mod_cast Nat.succ_le_of_lt (D_pos Y)
    have hNY : Y ≤ N Y := by
      calc
        Y = 1 * Y := by ring
        _ ≤ (D Y : ℝ) * Y := mul_le_mul_of_nonneg_right hD hY.le
    have hQexp : (Q Y : ℝ) ≤ Real.exp (Real.log Y / 2) := by
      simpa only [Real.exp_log (by exact_mod_cast Q_pos Y : (0 : ℝ) < Q Y)] using
        Real.exp_le_exp.mpr hQ
    calc
      (Q Y : ℝ) / N Y ≤ (Q Y : ℝ) / Y :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hY hNY
      _ ≤ Real.exp (Real.log Y / 2) / Y :=
        div_le_div_of_nonneg_right hQexp hY.le
      _ = Real.exp (-(Real.log Y / 2)) := by
        conv_lhs => rhs; rw [← Real.exp_log hY]
        rw [← Real.exp_sub]
        congr 1
        ring

theorem q_div_n_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → (Q Y : ℝ) / N Y ≤ ε :=
  eventually_atTop.mp (Q_div_N_tendsto.eventually (ge_mem_nhds hε))

theorem eventually_four_Q_le_N :
    ∀ᶠ Y : ℝ in atTop, 4 * (Q Y : ℝ) ≤ N Y := by
  filter_upwards [Q_div_N_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_gt_atTop (0 : ℝ)] with Y hQ hY
  have h := (div_le_iff₀ (N_pos hY)).mp hQ
  linarith

theorem four_q_le_n_threshold :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → 4 * (Q Y : ℝ) ≤ N Y :=
  eventually_atTop.mp eventually_four_Q_le_N

/-- Word length is also small compared with the actual sample scale. -/
theorem ell_div_N_tendsto :
    Tendsto (fun Y => (ell Y : ℝ) / N Y) atTop (𝓝 0) := by
  have hlog : Tendsto (fun Y : ℝ => Real.log Y ^ 2 / Y) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  apply squeeze_zero' ?_ ?_ hlog
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (Nat.cast_nonneg _) (N_pos hY).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ), lambda_tendsto.eventually_ge_atTop 0]
      with Y hY hlam
    have hY0 : 0 < Y := by linarith
    have hD : (1 : ℝ) ≤ D Y := by exact_mod_cast Nat.succ_le_of_lt (D_pos Y)
    have hNY : Y ≤ N Y := by
      calc
        Y = 1 * Y := by ring
        _ ≤ (D Y : ℝ) * Y := mul_le_mul_of_nonneg_right hD hY0.le
    have hlog0 : 0 ≤ Real.log Y := (Real.log_pos hY).le
    have hpow : lambda Y ^ 2 ≤ Real.log Y ^ 2 :=
      (sq_le_sq₀ hlam hlog0).mpr (Real.log_le_self hlog0)
    have hell : (ell Y : ℝ) ≤ Real.log Y ^ 2 :=
      (Nat.floor_le (sq_nonneg (lambda Y))).trans hpow
    calc
      (ell Y : ℝ) / N Y ≤ (ell Y : ℝ) / Y :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hY0 hNY
      _ ≤ Real.log Y ^ 2 / Y := div_le_div_of_nonneg_right hell hY0.le

theorem D_div_N_tendsto :
    Tendsto (fun Y => (D Y : ℝ) / N Y) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.congr
  intro Y
  have hD : (D Y : ℝ) ≠ 0 := by exact_mod_cast (D_pos Y).ne'
  simp only [N, ← one_div]
  field_simp

/-- The full error of the uniform position distribution tends to zero. -/
theorem position_error_tendsto :
    Tendsto (fun Y => 4 * ((Q Y : ℝ) + D Y) / N Y) atTop (𝓝 0) := by
  have h := (Q_div_N_tendsto.add D_div_N_tendsto).const_mul 4
  simpa only [add_zero, mul_zero, mul_add, add_div, mul_div_assoc] using h

theorem lambda_sq_div_Y_tendsto :
    Tendsto (fun Y => lambda Y ^ 2 / Y) atTop (𝓝 0) := by
  have hlog : Tendsto (fun Y : ℝ => Real.log Y ^ 2 / Y) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  apply squeeze_zero' ?_ ?_ hlog
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (sq_nonneg _) hY.le
  · filter_upwards [eventually_gt_atTop (1 : ℝ), lambda_tendsto.eventually_ge_atTop 0]
      with Y hY hlam
    have hlog0 : 0 ≤ Real.log Y := (Real.log_pos hY).le
    exact div_le_div_of_nonneg_right
      ((sq_le_sq₀ hlam hlog0).mpr (Real.log_le_self hlog0)) (by linarith)

theorem D_le_quarter_lambda {Y : ℝ} (hlam : 0 < lambda Y) (hnu : 16 ≤ nu Y) :
    (D Y : ℝ) ≤ lambda Y / 4 := by
  have hnu0 : 0 ≤ nu Y := by linarith
  have hs : Real.sqrt (nu Y) ≤ nu Y / 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hnu) hnu0]
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at h
    exact h
  calc
    (D Y : ℝ) ≤ Real.exp (Real.sqrt (nu Y)) := Nat.floor_le (Real.exp_pos _).le
    _ ≤ Real.exp (nu Y - Real.log 4) := Real.exp_le_exp.mpr (by linarith)
    _ = lambda Y / 4 := by
      rw [Real.exp_sub, nu, Real.exp_log hlam, Real.exp_log (by norm_num : (0 : ℝ) < 4)]

theorem LPrime_add_one_le_two_lambda_sq {Y : ℝ} (hlam : 18 ≤ lambda Y) :
    (LPrime Y : ℝ) + 1 ≤ 2 * lambda Y ^ 2 := by
  have hlam0 : 0 ≤ lambda Y := by linarith
  have hell : (ell Y : ℝ) ≤ lambda Y ^ 2 := Nat.floor_le (sq_nonneg _)
  have hx : (x0 Y : ℝ) < 16 * lambda Y + 1 := by
    simpa only [x0, K, Nat.cast_ofNat] using
      Nat.ceil_lt_add_one (show 0 ≤ 16 * lambda Y by positivity)
  simp only [LPrime, Nat.cast_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlam) hlam0]

/-- The full candidate list satisfies the exact cubic bound used in the
    paper. Simultaneously, all source shifts are at most N. -/
theorem eventually_candidates_bounds :
    ∀ᶠ Y : ℝ in atTop,
      ((candidates Y).card : ℝ) ≤ lambda Y ^ 3 ∧
      ∀ t : ℕ, t ∈ candidates Y → (t : ℝ) ≤ N Y := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 18, nu_tendsto.eventually_ge_atTop 16,
    eventually_gt_atTop (0 : ℝ),
    lambda_sq_div_Y_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with Y hlam hnu hY hratio
  have hlam0 : 0 < lambda Y := by linarith
  have hD := D_le_quarter_lambda hlam0 hnu
  have hL := LPrime_add_one_le_two_lambda_sq hlam
  have hlam3 : (2 : ℝ) ≤ lambda Y ^ 3 := by
    calc
      2 ≤ (18 : ℝ) ^ 3 := by norm_num
      _ ≤ lambda Y ^ 3 := pow_le_pow_left₀ (by norm_num) hlam 3
  have hproduct : (D Y : ℝ) * ((LPrime Y : ℝ) + 1) ≤ lambda Y ^ 3 / 2 := by
    calc
      (D Y : ℝ) * ((LPrime Y : ℝ) + 1) ≤
          (lambda Y / 4) * (2 * lambda Y ^ 2) :=
        mul_le_mul hD hL (by positivity) (by positivity)
      _ = lambda Y ^ 3 / 2 := by ring
  have hL_Y : (LPrime Y : ℝ) + 1 ≤ Y := by
    have h := (div_le_iff₀ hY).mp hratio
    linarith
  constructor
  · rw [card_candidates]
    push_cast
    linarith
  · intro t ht
    have htN : t ≤ D Y * (LPrime Y + 1) := by
      have h := mem_range.mp ht
      omega
    calc
      (t : ℝ) ≤ (D Y : ℝ) * ((LPrime Y : ℝ) + 1) := by exact_mod_cast htN
      _ ≤ (D Y : ℝ) * Y := mul_le_mul_of_nonneg_left hL_Y (Nat.cast_nonneg _)
      _ = N Y := rfl

theorem candidates_threshold :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ((candidates Y).card : ℝ) ≤ lambda Y ^ 3 ∧
      ∀ t : ℕ, t ∈ candidates Y → (t : ℝ) ≤ N Y :=
  eventually_atTop.mp eventually_candidates_bounds

theorem eventually_candidates_diameter :
    ∀ᶠ Y : ℝ in atTop, (D Y : ℝ) * (LPrime Y + 1) < lambda Y ^ 12 := by
  filter_upwards [eventually_candidates_bounds, lambda_tendsto.eventually_gt_atTop 1]
    with Y hbound hlam
  have hk := hbound.1
  rw [card_candidates] at hk
  push_cast at hk
  have h12 : lambda Y ^ 3 ≤ lambda Y ^ 12 := pow_le_pow_right₀ hlam.le (by norm_num)
  linarith

theorem candidates_diameter_threshold :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → (D Y : ℝ) * (LPrime Y + 1) < lambda Y ^ 12 :=
  eventually_atTop.mp eventually_candidates_diameter

/-- Every small prime has its own prime power in the modulus. -/
theorem primePower_dvd_Q {Y : ℝ} {p : ℕ} (hp : p ∈ (P Y).primesLE) :
    p ^ exponentQ Y p ∣ Q Y :=
  Finset.dvd_prod_of_mem (fun q => q ^ exponentQ Y q) hp

theorem D_sq_le_P {Y : ℝ} (hlam : 1 ≤ lambda Y) (hnu : 1 ≤ nu Y) :
    D Y ^ 2 ≤ P Y := by
  have hlam0 : 0 < lambda Y := by linarith
  have hs : Real.sqrt (nu Y) ≤ nu Y := Real.sqrt_le_self_iff.mpr (Or.inr hnu)
  have hD : (D Y : ℝ) ≤ Real.exp (Real.sqrt (nu Y)) := Nat.floor_le (Real.exp_pos _).le
  have hD0 : (0 : ℝ) ≤ D Y := Nat.cast_nonneg _
  have he : Real.exp (12 * nu Y) = lambda Y ^ 12 := by
    simpa only [Nat.cast_ofNat, nu, Real.exp_log hlam0] using Real.exp_nat_mul (nu Y) 12
  have hsq : (D Y : ℝ) ^ 2 ≤ lambda Y ^ 12 := by
    calc
      (D Y : ℝ) ^ 2 ≤ Real.exp (Real.sqrt (nu Y)) ^ 2 := by nlinarith
      _ = Real.exp (2 * Real.sqrt (nu Y)) := (Real.exp_nat_mul _ 2).symm
      _ ≤ Real.exp (12 * nu Y) := Real.exp_le_exp.mpr (by linarith)
      _ = lambda Y ^ 12 := he
  exact_mod_cast hsq.trans (Nat.le_ceil (lambda Y ^ 12))

theorem D_sq_le_primePower {Y : ℝ} (hnu : 1 ≤ nu Y) {p : ℕ} (hp : p.Prime) :
    D Y ^ 2 ≤ p ^ exponentQ Y p := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hceil : 30 * nu Y ≤ (exponentQ Y p : ℝ) * Real.log p :=
    (div_le_iff₀ hlog).mp (Nat.le_ceil (30 * nu Y / Real.log p))
  have hs : Real.sqrt (nu Y) ≤ nu Y := Real.sqrt_le_self_iff.mpr (Or.inr hnu)
  have hD : (D Y : ℝ) ≤ Real.exp (Real.sqrt (nu Y)) := Nat.floor_le (Real.exp_pos _).le
  have hD0 : (0 : ℝ) ≤ D Y := Nat.cast_nonneg _
  have he : Real.exp ((exponentQ Y p : ℝ) * Real.log p) =
      (p : ℝ) ^ exponentQ Y p := by
    rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hp.pos)]
  have hsq : (D Y : ℝ) ^ 2 ≤ (p : ℝ) ^ exponentQ Y p := by
    calc
      (D Y : ℝ) ^ 2 ≤ Real.exp (Real.sqrt (nu Y)) ^ 2 := by nlinarith
      _ = Real.exp (2 * Real.sqrt (nu Y)) := (Real.exp_nat_mul _ 2).symm
      _ ≤ Real.exp (30 * nu Y) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp ((exponentQ Y p : ℝ) * Real.log p) := Real.exp_le_exp.mpr hceil
      _ = (p : ℝ) ^ exponentQ Y p := he
  exact_mod_cast hsq

/-- The reserve is stronger than d|Q: every positive d≤D² divides Q. -/
theorem dvd_Q_of_le_D_sq {Y : ℝ} (hlam : 1 ≤ lambda Y) (hnu : 1 ≤ nu Y)
    {d : ℕ} (hd : 0 < d) (hD : d ≤ D Y ^ 2) : d ∣ Q Y := by
  apply (Nat.factorization_prime_le_iff_dvd hd.ne' (Q_pos Y).ne').mp
  intro p hp
  by_cases hpd : p ∣ d
  · have hpP : p ≤ P Y := (Nat.le_of_dvd hd hpd).trans (hD.trans (D_sq_le_P hlam hnu))
    have he : d.factorization p ≤ exponentQ Y p :=
      Nat.factorization_le_of_le_pow (hD.trans (D_sq_le_primePower hnu hp))
    have hQ : exponentQ Y p ≤ (Q Y).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Q_pos Y).ne').mp
        (primePower_dvd_Q (Nat.mem_primesLE.mpr ⟨hpP, hp⟩))
    exact he.trans hQ
  · simp only [Nat.factorization_eq_zero_of_not_dvd hpd, Nat.zero_le]

theorem dvd_q_threshold :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ d : ℕ, 0 < d → d ≤ D Y ^ 2 → d ∣ Q Y := by
  apply eventually_atTop.mp
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1]
    with Y hlam hnu
  exact fun _ hd hD => dvd_Q_of_le_D_sq hlam hnu hd hD

theorem prime_dvd_Q {Y : ℝ} (hnu : 0 < nu Y) {p : ℕ} (hp : p ∈ (P Y).primesLE) :
    p ∣ Q Y := by
  have hprime := Nat.prime_of_mem_primesLE hp
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
  have he : 1 ≤ exponentQ Y p :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (by positivity) hlog))
  have hpow : p ∣ p ^ exponentQ Y p := by
    simpa only [pow_one] using (pow_dvd_pow p he)
  exact hpow.trans (primePower_dvd_Q hp)

/-- Every small prime remains even after division by each dilation. -/
theorem prime_dvd_Q_div {Y : ℝ} (hlam : 1 ≤ lambda Y) (hnu : 1 ≤ nu Y)
    {d p : ℕ} (hd : 0 < d) (hdD : d ≤ D Y) (hp : p ∈ (P Y).primesLE) :
    p ∣ Q Y / d := by
  have hD1 : 1 ≤ D Y := Nat.succ_le_of_lt (D_pos Y)
  have hdsq : d ≤ D Y ^ 2 := by nlinarith
  have hdQ := dvd_Q_of_le_D_sq hlam hnu hd hdsq
  apply (Nat.dvd_div_iff_mul_dvd hdQ).mpr
  by_cases hpd : p ≤ d
  · have hmul : d * p ≤ D Y ^ 2 := by nlinarith
    exact dvd_Q_of_le_D_sq hlam hnu (Nat.mul_pos hd (Nat.prime_of_mem_primesLE hp).pos) hmul
  · have hcop := Nat.coprime_of_lt_prime hd.ne' (lt_of_not_ge hpd) (Nat.prime_of_mem_primesLE hp)
    exact hcop.symm.mul_dvd_of_dvd_of_dvd hdQ (prime_dvd_Q (by linarith) hp)

theorem prime_dvd_q_div_threshold :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ d p : ℕ,
      0 < d → d ≤ D Y → p ∈ (P Y).primesLE → p ∣ Q Y / d := by
  apply eventually_atTop.mp
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1]
    with Y hlam hnu
  exact fun _ _ hd hD hp => prime_dvd_Q_div hlam hnu hd hD hp

#print axioms Q_div_N_tendsto
#print axioms dvd_q_threshold
#print axioms prime_dvd_q_div_threshold
#print axioms candidates_threshold
#print axioms candidates_diameter_threshold

end LambertDigits.Arithmetic.Model.PaperParameter
