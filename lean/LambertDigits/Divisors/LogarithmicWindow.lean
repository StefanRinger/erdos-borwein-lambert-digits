import LambertDigits.Divisors.GeometricShift
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Uniform logarithmic window sizes

The elementary inequalities retain every positive integer center,
including the finite initial range, in  `thm:pisot-large-divisors`.
-/

noncomputable section

namespace LambertDigits.Divisors

/-- One logarithm controls both the positive center and the fixed additive padding. -/
theorem log_center_bounds {m : ℕ} (hm : 0 < m) :
    Real.log 2 ≤ Real.log (2 * (m : ℝ)) ∧
      Real.log ((m : ℝ) + 2) ≤ 2 * Real.log (2 * (m : ℝ)) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM : 0 < 2 * (m : ℝ) := by positivity
  refine ⟨Real.log_le_log (by norm_num) (by linarith), ?_⟩
  have hh : (m : ℝ) + 2 ≤ (2 * (m : ℝ)) ^ 2 := by nlinarith
  have hl := Real.log_le_log (show 0 < (m : ℝ) + 2 by positivity) hh
  simpa only [Real.log_pow, Nat.cast_ofNat] using hl

/-- A polynomially bounded amplitude needs only a logarithmic positive shift. -/
theorem geometricShift_logarithmic_bound
    {β B : ℝ} (hβ : 1 < β) (hB : 0 < B) (e : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (m : ℕ), 0 < m → ∀ A : ℝ,
      1 ≤ A → A ≤ B * ((m : ℝ) + 2) ^ e →
        (geometricShift β A : ℝ) ≤ L * Real.log (2 * (m : ℝ)) := by
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let U : ℝ := |Real.log (4 * B)| + Real.log β
  let L : ℝ := (U / Real.log 2 + 2 * e) / Real.log β
  have hU : 0 < U := by dsimp [U]; linarith [abs_nonneg (Real.log (4 * B))]
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro m hm A hA hAB
  have hm2 : 0 < (m : ℝ) + 2 := by positivity
  obtain ⟨hlog2, hlogm⟩ := log_center_bounds hm
  have hlogA : Real.log (4 * A) ≤
      Real.log (4 * B) + (e : ℝ) * Real.log ((m : ℝ) + 2) := by
    have hh := Real.log_le_log (show 0 < 4 * A by linarith)
      (mul_le_mul_of_nonneg_left hAB (by norm_num : (0 : ℝ) ≤ 4))
    have he : 4 * (B * ((m : ℝ) + 2) ^ e) = (4 * B) * ((m : ℝ) + 2) ^ e := by ring
    rw [he, Real.log_mul (by positivity) (pow_ne_zero _ hm2.ne'), Real.log_pow] at hh
    exact hh
  have hshift := (geometricShift_spec hβ hA).2.2.2
  rw [Real.logb] at hshift
  have hshift' : (geometricShift β A : ℝ) * Real.log β ≤
      Real.log (4 * A) + Real.log β := by
    have hh := (mul_le_mul_of_nonneg_right hshift hlβ.le)
    field_simp [hlβ.ne'] at hh
    exact hh
  have hconst : U ≤ (U / Real.log 2) * Real.log (2 * (m : ℝ)) := by
    calc
      U = (U / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog2 (div_nonneg hU.le hl2.le)
  have hnum : (geometricShift β A : ℝ) * Real.log β ≤
      (U / Real.log 2 + 2 * (e : ℝ)) * Real.log (2 * (m : ℝ)) := by
    have hlogabs := le_abs_self (Real.log (4 * B))
    have hmul := mul_le_mul_of_nonneg_left hlogm (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
    dsimp [U] at hconst
    nlinarith
  dsimp [L]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hlβ).mpr hnum

/-- A logarithmic window suppresses every fixed polynomial prefactor,
uniformly over all positive integer centers and all allowed shifts. -/
theorem exponential_polynomial_log_window
    {c D ε L : ℝ} (hc : 0 < c) (hD : 0 < D) (hε : 0 < ε)
    (hL : 0 < L) (e : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m j : ℕ), 0 < m →
      (j : ℝ) ≤ L * Real.log (2 * (m : ℝ)) → ∀ W : ℝ,
      K * Real.log (2 * (m : ℝ)) < W →
      D * ((m : ℝ) + 2) ^ e * Real.exp (c * j - c * W / 6) < ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let U : ℝ := (|Real.log (D / ε)| + 1) / Real.log 2
  let K : ℝ := 6 / c * (U + 2 * e + c * L)
  have hU : 0 < U := by dsimp [U]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hKeq : c * K / 6 = U + 2 * e + c * L := by
    dsimp [K]
    field_simp
  refine ⟨K, hK, ?_⟩
  intro m j hm hj W hW
  obtain ⟨hlog2, hlogm⟩ := log_center_bounds hm
  have hm2 : 0 < (m : ℝ) + 2 := by positivity
  have hconstant : Real.log (D / ε) ≤ U * Real.log (2 * (m : ℝ)) := by
    calc
      _ ≤ |Real.log (D / ε)| := le_abs_self _
      _ ≤ |Real.log (D / ε)| + 1 := by linarith
      _ = U * Real.log 2 := by dsimp [U]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog2 hU.le
  have hW' : (U + 2 * (e : ℝ) + c * L) * Real.log (2 * (m : ℝ)) < c * W / 6 := by
    have hh := mul_lt_mul_of_pos_left hW (div_pos hc (by norm_num : (0 : ℝ) < 6))
    convert hh using 1
    · rw [← hKeq]
      ring
    · ring
  have hj' := mul_le_mul_of_nonneg_left hj hc.le
  have hm' := mul_le_mul_of_nonneg_left hlogm (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
  have hnegative : Real.log (D / ε) + (e : ℝ) * Real.log ((m : ℝ) + 2) +
      c * j - c * W / 6 < 0 := by nlinarith
  apply (Real.log_lt_log_iff (by positivity) hε).mp
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_mul hD.ne' (pow_ne_zero _ hm2.ne'), Real.log_pow, Real.log_exp]
  rw [Real.log_div hD.ne' hε.ne'] at hnegative
  linarith

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.log_center_bounds
#print axioms LambertDigits.Divisors.geometricShift_logarithmic_bound
#print axioms LambertDigits.Divisors.exponential_polynomial_log_window
