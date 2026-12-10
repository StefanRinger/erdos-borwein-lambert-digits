import LambertDigits.Foundations.Canonical.PrimeInputs.PrimeBlockSiegel

/-!
# Absorbing the Siegel–Walfisz and prime-power errors

Only the fixed power K=2 is needed. All thresholds and constants are
independent of the modulus and character.
-/

noncomputable section
open Filter
open scoped Topology Classical

namespace LambertDigits.PrimeInputs

/-- The exponential SW rate also absorbs the additional factor log x
created when summing over residue classes. -/
theorem eventually_log_mul_exp_sqrt_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      Real.log x * Real.exp (-c * Real.sqrt (Real.log x)) ≤
        1 / (Real.log x) ^ (2 : ℕ) := by
  have hlim : Tendsto (fun x : ℝ => Real.sqrt (Real.log x) ^ (6 : ℕ) *
      Real.exp (-c * Real.sqrt (Real.log x))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_ofNat] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 : ℝ) c hc).comp
        (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hh hx
  have hs : Real.sqrt (Real.log x) ^ 2 = Real.log x :=
    Real.sq_sqrt (by linarith)
  have hp : Real.sqrt (Real.log x) ^ (6 : ℕ) = (Real.log x) ^ (3 : ℕ) := by
    calc
      _ = (Real.sqrt (Real.log x) ^ 2) ^ (3 : ℕ) := by ring
      _ = _ := by rw [hs]
  rw [hp] at hh
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log x))).mpr
  nlinarith

/-- The elementary prime-power error from Chebyshev is smaller than
x/log²x for sufficiently large x. -/
theorem eventually_primePower_error_le :
    ∀ᶠ x : ℝ in atTop,
      2 * Real.sqrt x * Real.log x ≤ x / (Real.log x) ^ (2 : ℕ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ))
    (3 : ℝ) (by norm_num)).bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hsmall, eventually_ge_atTop (Real.exp 1)] with x hh hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hl : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hl0 : 0 < Real.log x := by linarith
  have hroot : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hh' : (Real.log x) ^ (3 : ℕ) ≤ (1 / 2 : ℝ) * Real.sqrt x := by
    simpa only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl0.le 3), abs_of_nonneg (Real.sqrt_nonneg x)] using hh
  apply (le_div_iff₀ (sq_pos_of_pos hl0)).mpr
  have hm := mul_le_mul_of_nonneg_left hh' hroot.le
  nlinarith [hs]

/-- The progression theorem gives the uniform prime-logarithm contract
actually used, including the principal character. -/
theorem prime_log_siegel_walfisz_of_siegel_walfisz (hSW : SiegelWalfisz) :
    primeLogSiegelWalfisz := by
  obtain ⟨c, C, hc, hC, hmain⟩ := siegel_walfisz_prime_log_sum_all hSW 1 zero_lt_one
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    ((eventually_log_mul_exp_sqrt_le c hc).and eventually_primePower_error_le)
  refine ⟨C + 1, max (Real.exp 1) (max 2 x₀), by linarith,
    le_max_left _ _, ?_⟩
  intro x hx q hq hqlog χ
  have hxe : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxx₀ : x₀ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxpos : 0 < x := by linarith
  have hlogsq : 0 < (Real.log x) ^ (2 : ℕ) :=
    sq_pos_of_pos (Real.log_pos (by linarith))
  have hb := hmain x hx2 q hq (by simpa using hqlog) χ
  have he := (hx₀ x hxx₀).1
  have hp := (hx₀ x hxx₀).2
  calc
    _ ≤ (q : ℝ) * (C * x * Real.exp (-c * Real.sqrt (Real.log x))) +
        2 * Real.sqrt x * Real.log x := hb
    _ ≤ Real.log x * (C * x * Real.exp (-c * Real.sqrt (Real.log x))) +
        x / (Real.log x) ^ (2 : ℕ) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hqlog (by positivity)) hp
    _ = C * x * (Real.log x * Real.exp (-c * Real.sqrt (Real.log x))) +
        x / (Real.log x) ^ (2 : ℕ) := by ring
    _ ≤ C * x * (1 / (Real.log x) ^ (2 : ℕ)) +
        x / (Real.log x) ^ (2 : ℕ) := by gcongr
    _ = _ := by ring

#print axioms prime_log_siegel_walfisz_of_siegel_walfisz

end LambertDigits.PrimeInputs
