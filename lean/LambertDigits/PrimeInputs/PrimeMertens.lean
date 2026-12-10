import LambertDigits.PrimeInputs.Foundations
import LambertDigits.Arithmetic.Model.Mertens
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Mertens masses of the three blocks in Proposition

Every reciprocal-prime bound comes from the already established
`LambertDigits.Arithmetic.Model.mertens_window_threshold`. No further prime-number theorem
is assumed in this module.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.PrimeInputs

/-- The fixed outer parameter in all three cases tends to infinity. -/
theorem lambda_tendsto : Tendsto LambertDigits.Collision.lambda atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem modulus_bound_tendsto : Tendsto modulusBound atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 125)).comp Real.tendsto_log_atTop

theorem exp_log_rpow_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun X : ℝ => Real.exp ((Real.log X) ^ r)) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hr).comp Real.tendsto_log_atTop)

theorem block_lower_bound_tendsto : Tendsto blockLowerBound atTop atTop :=
  exp_log_rpow_tendsto (by norm_num)

theorem mean_lower_bound_tendsto : Tendsto meanLowerBound atTop atTop :=
  exp_log_rpow_tendsto (by norm_num)

theorem small_upper_bound_tendsto : Tendsto smallUpperBound atTop atTop :=
  exp_log_rpow_tendsto (by norm_num)

theorem log_rpow_eq_exp_lambda {X r : ℝ} (hX : 1 < X) :
    (Real.log X) ^ r = Real.exp (r * LambertDigits.Collision.lambda X) := by
  rw [Real.rpow_def_of_pos (Real.log_pos hX)]
  congr 1
  unfold LambertDigits.Collision.lambda
  ring

theorem log_log_exp_log_rpow {X r : ℝ} (hX : 1 < X) :
    Real.log (Real.log (Real.exp ((Real.log X) ^ r))) = r * LambertDigits.Collision.lambda X := by
  simp only [Real.log_exp, Real.log_rpow (Real.log_pos hX), LambertDigits.Collision.lambda]

theorem exp_log_rpow_le_self {X r : ℝ} (hX : 0 < X)
    (hlog : 1 ≤ Real.log X) (hr : r ≤ 1) :
    Real.exp ((Real.log X) ^ r) ≤ X := by
  calc
    Real.exp ((Real.log X) ^ r) ≤ Real.exp (Real.log X) :=
      Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hlog hr)
    _ = X := Real.exp_log hX

/-- The lower small-height endpoint precedes its upper endpoint. -/
theorem modulus_bound_le_small_upper_bound {X : ℝ} (hX : 1 < X)
    (hl : 0 ≤ LambertDigits.Collision.lambda X) : modulusBound X ≤ smallUpperBound X := by
  rw [modulusBound, log_rpow_eq_exp_lambda hX, smallUpperBound,
    log_rpow_eq_exp_lambda hX]
  apply Real.exp_le_exp.mpr
  have he := Real.add_one_le_exp ((1 / 4 : ℝ) * LambertDigits.Collision.lambda X)
  nlinarith

/-- Mertens on the long block: λ/8 is a convenient absolute lower bound. -/
theorem eventually_block_primeWindow_lower :
    ∀ᶠ X : ℝ in atTop,
      LambertDigits.Collision.lambda X / 8 ≤ LambertDigits.Arithmetic.Model.primeWindow (blockLowerBound X) X := by
  obtain ⟨Y₀, _, hM⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 zero_lt_one
  filter_upwards [block_lower_bound_tendsto.eventually_ge_atTop Y₀,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    lambda_tendsto.eventually_ge_atTop 8,
    eventually_gt_atTop (1 : ℝ)] with X hY hlog hl hX
  have hord : blockLowerBound X ≤ X := exp_log_rpow_le_self (zero_lt_one.trans hX) hlog (by norm_num)
  have h := (abs_le.mp (hM _ _ hY hord)).1
  have heq : Real.log (Real.log X) - Real.log (Real.log (blockLowerBound X)) =
      LambertDigits.Collision.lambda X / 4 := by
    rw [blockLowerBound, log_log_exp_log_rpow hX]
    unfold LambertDigits.Collision.lambda
    ring
  rw [heq] at h
  linarith

/-- Mertens on the middle principal-character block. -/
theorem eventually_mean_prime_window_lower :
    ∀ᶠ X : ℝ in atTop,
      LambertDigits.Collision.lambda X / 4 ≤
        LambertDigits.Arithmetic.Model.primeWindow (meanLowerBound X) (X ^ (2 : ℕ)) := by
  obtain ⟨Y₀, _, hM⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 zero_lt_one
  filter_upwards [mean_lower_bound_tendsto.eventually_ge_atTop Y₀,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    lambda_tendsto.eventually_ge_atTop 4,
    eventually_gt_atTop (1 : ℝ)] with X hY hlog hl hX
  have hord : meanLowerBound X ≤ X ^ (2 : ℕ) := by
    exact (exp_log_rpow_le_self (zero_lt_one.trans hX) hlog (by norm_num)).trans (by nlinarith)
  have h := (abs_le.mp (hM _ _ hY hord)).1
  have heq : Real.log (Real.log (X ^ (2 : ℕ))) -
      Real.log (Real.log (meanLowerBound X)) =
      LambertDigits.Collision.lambda X / 2 + Real.log 2 := by
    rw [meanLowerBound, log_log_exp_log_rpow hX, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hX).ne']
    unfold LambertDigits.Collision.lambda
    ring
  rw [heq] at h
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  linarith

/-- Mertens on the elementary small principal-character block.
The lost term log λ is o(λ), with a single absolute threshold. -/
theorem eventually_small_prime_window_lower :
    ∀ᶠ X : ℝ in atTop,
      LambertDigits.Collision.lambda X / 8 ≤
        LambertDigits.Arithmetic.Model.primeWindow (modulusBound X) (smallUpperBound X) := by
  obtain ⟨Y₀, _, hM⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 zero_lt_one
  have hratio : Tendsto (fun X : ℝ =>
      Real.log (LambertDigits.Collision.lambda X) / LambertDigits.Collision.lambda X) atTop (𝓝 0) := by
    simpa only [LambertDigits.Arithmetic.Model.PaperParameter.nu, LambertDigits.Arithmetic.Model.PaperParameter.lambda,
      LambertDigits.Collision.lambda] using LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto
  filter_upwards [modulus_bound_tendsto.eventually_ge_atTop Y₀,
    lambda_tendsto.eventually_ge_atTop 16,
    hratio.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)),
    eventually_gt_atTop (1 : ℝ)] with X hY hl hratioX hX
  have hlpos : 0 < LambertDigits.Collision.lambda X := by linarith
  have hord := modulus_bound_le_small_upper_bound hX hlpos.le
  have h := (abs_le.mp (hM _ _ hY hord)).1
  have heq : Real.log (Real.log (smallUpperBound X)) -
      Real.log (Real.log (modulusBound X)) =
      LambertDigits.Collision.lambda X / 4 - Real.log (LambertDigits.Collision.lambda X) - Real.log (1 / 125 : ℝ) := by
    rw [smallUpperBound, log_log_exp_log_rpow hX, modulusBound,
      Real.log_rpow (Real.log_pos hX)]
    change (1 / 4 : ℝ) * LambertDigits.Collision.lambda X -
      Real.log ((1 / 125 : ℝ) * LambertDigits.Collision.lambda X) = _
    rw [Real.log_mul (by norm_num : (1 / 125 : ℝ) ≠ 0) hlpos.ne']
    ring
  rw [heq] at h
  have hratio' : Real.log (LambertDigits.Collision.lambda X) ≤ LambertDigits.Collision.lambda X / 16 := by
    have hh := (div_le_iff₀ hlpos).mp hratioX
    linarith
  have hlog : Real.log (1 / 125 : ℝ) ≤ 0 :=
    Real.log_nonpos (by norm_num) (by norm_num)
  linarith

#print axioms eventually_block_primeWindow_lower
#print axioms eventually_mean_prime_window_lower
#print axioms eventually_small_prime_window_lower

end LambertDigits.PrimeInputs
