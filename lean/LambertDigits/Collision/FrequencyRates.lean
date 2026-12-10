import LambertDigits.Collision.Foundations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Frequency parameters fixed at the outer X

None of the following parameters is reevaluated during the u integral.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Collision

def H (X : ℝ) : ℕ := ⌈lambda X ^ (2 : ℕ)⌉₊
def L₀ (X : ℝ) : ℝ := (lambda X) ^ (1 / 4 : ℝ)
def w (X : ℝ) : ℕ := ⌈(Real.log (lambda X)) ^ (2 : ℕ)⌉₊

theorem lambda_tendsto : Tendsto lambda atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem sqrt_lambda_tendsto :
    Tendsto (fun X => Real.sqrt (lambda X)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp lambda_tendsto

theorem L₀_tendsto : Tendsto L₀ atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp lambda_tendsto

theorem eventually_H_le_two_sq :
    ∀ᶠ X : ℝ in atTop, (H X : ℝ) ≤ 2 * lambda X ^ (2 : ℕ) := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1] with X hX
  have hceil := Nat.ceil_lt_add_one (sq_nonneg (lambda X))
  have hsq : (1 : ℝ) ≤ lambda X ^ (2 : ℕ) := one_le_pow₀ hX
  change (H X : ℝ) < lambda X ^ (2 : ℕ) + 1 at hceil
  linarith

/-- The exact order required by the imported theorem still vanishes after
summation over all gaps up to H. No stronger correlation rate is assumed. -/
theorem H_mul_exp_sqrt_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X => (H X : ℝ) * Real.exp (-a * Real.sqrt (lambda X)))
      atTop (𝓝 0) := by
  have hpoly : Tendsto
      (fun X => lambda X ^ (2 : ℕ) * Real.exp (-a * Real.sqrt (lambda X)))
      atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 a ha).comp
      sqrt_lambda_tendsto
    apply ht.congr'
    filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with X hX
    simp only [Function.comp_apply, Real.rpow_ofNat]
    rw [show Real.sqrt (lambda X) ^ (4 : ℕ) = lambda X ^ (2 : ℕ) by
      calc
        Real.sqrt (lambda X) ^ (4 : ℕ) = (Real.sqrt (lambda X) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
        _ = lambda X ^ (2 : ℕ) := by rw [Real.sq_sqrt hX]]
  apply squeeze_zero'
    (Eventually.of_forall fun X => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  · filter_upwards [eventually_H_le_two_sq] with X hX
    calc
      (H X : ℝ) * Real.exp (-a * Real.sqrt (lambda X)) ≤
          (2 * lambda X ^ (2 : ℕ)) * Real.exp (-a * Real.sqrt (lambda X)) :=
        mul_le_mul_of_nonneg_right hX (Real.exp_pos _).le
      _ = 2 * (lambda X ^ (2 : ℕ) * Real.exp (-a * Real.sqrt (lambda X))) := by ring
  · simpa using hpoly.const_mul 2

/-- Eventually, the entire range of source gaps lies in the uniform shift
range of the imported theorem, paper 2474–2476. -/
theorem eventually_H_le_importRange {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, (H X : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) := by
  filter_upwards [(H_mul_exp_sqrt_tendsto ha).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with X hX
  rw [neg_mul, Real.exp_neg] at hX
  have h := (mul_inv_lt_iff₀ (Real.exp_pos (a * Real.sqrt (lambda X)))).mp hX
  simpa using h.le

/-- The normalized Fourier kernel has width L₀; the truncated remainder
height w from small and large primes is negligible in comparison. -/
theorem w_div_L₀_tendsto : Tendsto (fun X => (w X : ℝ) / L₀ X) atTop (𝓝 0) := by
  have hlog : Tendsto (fun X => (Real.log (lambda X)) ^ (2 : ℕ) / L₀ X)
      atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop 2
      (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    simpa [L₀, Real.rpow_ofNat, Function.comp_def] using hh.comp lambda_tendsto
  have hone : Tendsto (fun X => 1 / L₀ X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L₀_tendsto
  apply squeeze_zero'
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with X hX
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hX _)
  · filter_upwards [lambda_tendsto.eventually_gt_atTop 0] with X hX
    have hceil := (Nat.ceil_lt_add_one (sq_nonneg (Real.log (lambda X)))).le
    have hL : 0 < L₀ X := Real.rpow_pos_of_pos hX _
    calc
      (w X : ℝ) / L₀ X ≤ ((Real.log (lambda X)) ^ (2 : ℕ) + 1) / L₀ X :=
        div_le_div_of_nonneg_right hceil hL.le
      _ = (Real.log (lambda X)) ^ (2 : ℕ) / L₀ X + 1 / L₀ X := add_div _ _ _
  · simpa using hlog.add hone

end LambertDigits.Collision
