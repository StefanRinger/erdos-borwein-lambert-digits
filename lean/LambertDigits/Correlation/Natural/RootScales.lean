import LambertDigits.Correlation.Logarithmic.BridgeTT
import LambertDigits.Collision.ImportShifts

/-!
# Uniform control of the finite root-scale sequence

The finer log-log loss is at most `3 log λ_Z`. All root scales used
grow together to infinity; even their square roots overtake the entire
original shift range.
-/

noncomputable section
open Filter
open scoped Classical Topology

namespace LambertDigits.Correlation.Natural

/-- The exact inner calculation from the existing root-scale bridge. -/
theorem lambda_root_scale_ge_fine {Z : ℝ} (hZ : 1 < Z)
    (_hL : 1 ≤ LambertDigits.Collision.lambda Z) {k : ℕ}
    (hk : k < Nat.clog 2 ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊) :
    LambertDigits.Collision.lambda Z - 3 * Real.log (LambertDigits.Collision.lambda Z) ≤
      LambertDigits.Collision.lambda (LambertDigits.Correlation.Logarithmic.rootScale Z k) := by
  have h2k : 2 ^ k < ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊ :=
    (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hk
  have h2k_le : (2 : ℝ) ^ k ≤ (LambertDigits.Collision.lambda Z) ^ (3 : ℕ) := by
    have hh := (Nat.lt_ceil.mp h2k).le
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have hlog_eq : Real.log (LambertDigits.Correlation.Logarithmic.rootScale Z k) = Real.log Z / (2 : ℝ) ^ k := by
    rw [LambertDigits.Correlation.Logarithmic.log_root_scale (by linarith), one_div_pow, one_div_mul_eq_div]
  have hlam_eq : LambertDigits.Collision.lambda (LambertDigits.Correlation.Logarithmic.rootScale Z k) =
      LambertDigits.Collision.lambda Z - Real.log ((2 : ℝ) ^ k) := by
    unfold LambertDigits.Collision.lambda
    rw [hlog_eq, Real.log_div (Real.log_pos hZ).ne' (by positivity)]
  have hlog2k : Real.log ((2 : ℝ) ^ k) ≤ 3 * Real.log (LambertDigits.Collision.lambda Z) := by
    calc
      _ ≤ Real.log ((LambertDigits.Collision.lambda Z) ^ (3 : ℕ)) :=
        Real.log_le_log (by positivity) h2k_le
      _ = _ := by rw [Real.log_pow]; ring
  rw [hlam_eq]
  linarith

/-- The smaller outer scale eventually exceeds every fixed bound,
simultaneously for all indices of the logarithmic decomposition. -/
theorem eventually_root_scale_ge (B : ℝ) :
    ∀ᶠ Z : ℝ in atTop,
      ∀ k : ℕ, k < Nat.clog 2 ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊ →
        B ≤ LambertDigits.Correlation.Logarithmic.rootScale Z k := by
  let T := max 2 B
  have hT1 : (1 : ℝ) < T := by dsimp [T]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hTpos : 0 < T := by linarith
  filter_upwards [LambertDigits.Correlation.Logarithmic.eventually_root_scale_lambda_bounds,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (2 * LambertDigits.Collision.lambda T)] with Z hws hLT
  obtain ⟨hZ1, _hL2, _hpowK, hbounds⟩ := hws
  intro k hk
  have hX1 := LambertDigits.Correlation.Logarithmic.one_lt_root_scale hZ1 k
  have hLX := (hbounds k hk).1
  have hLT_X : LambertDigits.Collision.lambda T ≤ LambertDigits.Collision.lambda (LambertDigits.Correlation.Logarithmic.rootScale Z k) := by
    linarith
  have hlog : Real.log T ≤ Real.log (LambertDigits.Correlation.Logarithmic.rootScale Z k) :=
    (Real.log_le_log_iff (Real.log_pos hT1) (Real.log_pos hX1)).mp hLT_X
  have hTX : T ≤ LambertDigits.Correlation.Logarithmic.rootScale Z k :=
    (Real.log_le_log_iff hTpos (by linarith)).mp hlog
  exact (le_max_right 2 B).trans hTX

/-- A fixed factor before `H` is negligible relative to the inner
square-root scale. The proof uses the already available rates. -/
theorem eventually_nine_H_le_sqrt :
    ∀ᶠ X : ℝ in atTop, 9 * (LambertDigits.Collision.H X : ℝ) ≤ Real.sqrt X := by
  have hlim := (LambertDigits.Collision.H_mul_exp_sqrt_tendsto
    (show (0 : ℝ) < 1 by norm_num)).const_mul (9 : ℝ)
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    LambertDigits.Collision.eventually_importRange_lt_sqrt 1] with X hsmall hroot
  have he : (9 * (LambertDigits.Collision.H X : ℝ)) /
      Real.exp (Real.sqrt (LambertDigits.Collision.lambda X)) ≤ 1 := by
    simpa only [neg_one_mul, Real.exp_neg, div_eq_mul_inv, mul_assoc] using hsmall
  have hb := (div_le_one (Real.exp_pos (Real.sqrt (LambertDigits.Collision.lambda X)))).mp he
  exact hb.trans (by simpa only [one_mul] using hroot.le)

/-- At every root scale used, the full original shift range lies below
all inner scales `u ≥ √X`. -/
theorem eventually_shift_le_root_scale :
    ∀ᶠ Z : ℝ in atTop,
      ∀ k : ℕ, k < Nat.clog 2 ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊ →
        2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤
          Real.sqrt (LambertDigits.Correlation.Logarithmic.rootScale Z k) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp eventually_nine_H_le_sqrt
  filter_upwards [LambertDigits.Correlation.Logarithmic.eventually_root_scale_lambda_bounds,
    eventually_root_scale_ge X₀] with Z hws hge
  obtain ⟨_hZ1, hL2, _hpowK, hbounds⟩ := hws
  intro k hk
  let X := LambertDigits.Correlation.Logarithmic.rootScale Z k
  have hLX : (1 / 2 : ℝ) * LambertDigits.Collision.lambda Z ≤ LambertDigits.Collision.lambda X := (hbounds k hk).1
  have hLX1 : 1 ≤ LambertDigits.Collision.lambda X := by linarith
  have hcomp : LambertDigits.Collision.lambda Z ≤ 2 * LambertDigits.Collision.lambda X := by linarith
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ LambertDigits.Collision.lambda Z) hcomp 2
  have hsq1 : (1 : ℝ) ≤ (LambertDigits.Collision.lambda X) ^ (2 : ℕ) := one_le_pow₀ hLX1
  have hceil : (LambertDigits.Collision.lambda X) ^ (2 : ℕ) ≤ (LambertDigits.Collision.H X : ℝ) := Nat.le_ceil _
  have hpoly : 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤ 9 * (LambertDigits.Collision.H X : ℝ) := by
    nlinarith
  exact hpoly.trans (hX₀ X (hge k hk))

#check @lambda_root_scale_ge_fine
#check @eventually_root_scale_ge
#check @eventually_shift_le_root_scale
#print axioms lambda_root_scale_ge_fine
#print axioms eventually_root_scale_ge
#print axioms eventually_nine_H_le_sqrt
#print axioms eventually_shift_le_root_scale

end LambertDigits.Correlation.Natural
