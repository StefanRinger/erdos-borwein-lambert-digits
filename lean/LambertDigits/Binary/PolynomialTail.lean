import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FarTailMean
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniformly vanishing polynomially bounded tails beyond four times the scale

For `n ≥ 2m`, a scaled denominator `b^(m-n)` is bounded by
`(sqrt b)^(-n)`. The latter has a summable polynomial majorant. Thus its
ordinary tail supplies one bound uniform over every coefficient function
with the fixed polynomial growth constants, including all finite cutoffs.
-/

noncomputable section
open Finset Filter
open scoped Topology BigOperators

namespace LambertDigits.Binary

/-- The literal source tail after a natural cutoff. -/
def coefficientTail (b : ℝ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑' q : ℕ, f (q + N + 1) / b ^ (q + N + 1)

/-- One majorant for all coefficient functions with the prescribed growth bound. -/
def polynomialSqrtTail (b C : ℝ) (k N : ℕ) : ℝ :=
  ∑' q : ℕ, C * ((q + N + 1 : ℕ) : ℝ) ^ k / (Real.sqrt b) ^ (q + N + 1)

theorem polynomialSqrtTail_nonneg {b C : ℝ} (hC : 0 ≤ C) (k N : ℕ) :
    0 ≤ polynomialSqrtTail b C k N := by
  unfold polynomialSqrtTail
  positivity

/-- Polynomial times a geometric weight is summable, including the shifted tail. -/
theorem summable_polynomialSqrtTail {b : ℝ} (hb : 1 < b) (C : ℝ) (k N : ℕ) :
    Summable (fun q : ℕ =>
      C * ((q + N + 1 : ℕ) : ℝ) ^ k / (Real.sqrt b) ^ (q + N + 1)) := by
  have hs : 1 < Real.sqrt b := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by simpa using hb)
  have h := ((summable_nat_add_iff N).mpr
    (LambertDigits.Digits.Foundation.Resonant.summable_polynomial_geometric hs k)).mul_left C
  simpa only [mul_div_assoc] using h

/-- The common polynomial-geometric tail tends to zero. -/
theorem polynomialSqrtTail_tendsto (b C : ℝ) (k : ℕ) :
    Tendsto (polynomialSqrtTail b C k) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun q : ℕ => C * ((q + 1 : ℕ) : ℝ)^k / (Real.sqrt b)^(q + 1))

/-- A denominator keeps at least half its exponential decay beyond the scaled prefix. -/
theorem scaled_geometric_le_sqrt {b : ℝ} (hb : 1 < b) {m n : ℕ} (hmn : 2 * m ≤ n) :
    b ^ m / b ^ n ≤ 1 / (Real.sqrt b) ^ n := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hs0 : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hs1 : 1 ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) hb0.le).mpr (by nlinarith)
  apply (div_le_div_iff₀ (pow_pos hb0 _) (pow_pos hs0 _)).mpr
  rw [one_mul]
  calc
    b ^ m * (Real.sqrt b)^n = (Real.sqrt b) ^ (2 * m + n) := by
      rw [pow_add, pow_mul, Real.sq_sqrt hb0.le]
    _ ≤ (Real.sqrt b) ^ (2 * n) := pow_le_pow_right₀ hs1 (by omega)
    _ = b ^ n := by rw [pow_mul, Real.sq_sqrt hb0.le]

/-- The complete far-tail estimate, uniform in the coefficient function. -/
theorem scaled_coefficientTail_norm_le {b C : ℝ} (hb : 1 < b) (hC : 0 ≤ C)
    (k : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, 0 < n → |f n| ≤ C * (n : ℝ)^k)
    (m N : ℕ) (hm : 2 * m ≤ N) :
    ‖b ^ m * coefficientTail b f N‖ ≤ polynomialSqrtTail b C k N := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hpoint (q : ℕ) : ‖b ^ m * (f (q + N + 1) / b ^ (q + N + 1))‖ ≤
      C * ((q + N + 1 : ℕ) : ℝ)^k / (Real.sqrt b)^(q + N + 1) := by
    calc
      _ = |f (q + N + 1)| * (b ^ m / b ^ (q + N + 1)) := by
        rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (pow_pos hb0 _), abs_of_pos (pow_pos hb0 _)]
        ring
      _ ≤ (C * ((q + N + 1 : ℕ) : ℝ)^k) * (1 / (Real.sqrt b)^(q + N + 1)) :=
        mul_le_mul (hf _ (by omega)) (scaled_geometric_le_sqrt hb (by omega))
          (by positivity) (by positivity)
      _ = _ := by ring
  have hs := summable_polynomialSqrtTail hb C k N
  have hnorm : Summable (fun q : ℕ =>
      ‖b ^ m * (f (q + N + 1) / b ^ (q + N + 1))‖) :=
    Summable.of_nonneg_of_le (fun q => norm_nonneg _) hpoint hs
  calc
    _ = ‖∑' q : ℕ, b ^ m * (f (q + N + 1) / b ^ (q + N + 1))‖ := by
      rw [tsum_mul_left]
      rfl
    _ ≤ ∑' q : ℕ, ‖b ^ m * (f (q + N + 1) / b ^ (q + N + 1))‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ _ := hnorm.tsum_le_tsum hpoint hs

/-- The vanishing error is uniform in all coefficients satisfying the same bound. -/
theorem scaled_coefficientTail_uniform {b C : ℝ} (hb : 1 < b) (hC : 0 ≤ C)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ,
      (∀ n : ℕ, 0 < n → |f n| ≤ C * (n : ℝ)^k) →
      ∀ m : ℕ, 2 * m ≤ N → ‖b ^ m * coefficientTail b f N‖ < ε := by
  filter_upwards [(polynomialSqrtTail_tendsto b C k).eventually (gt_mem_nhds hε)] with N hN
  intro f hf m hm
  exact (scaled_coefficientTail_norm_le hb hC k f hf m N hm).trans_lt hN

/-- Real-scale version, covering exactly sources `n > 4Y` and exponents `m ≤ 2Y`. -/
theorem real_scale_coefficientTail_uniform {b C : ℝ} (hb : 1 < b) (hC : 0 ≤ C)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ f : ℕ → ℝ,
      (∀ n : ℕ, 0 < n → |f n| ≤ C * (n : ℝ)^k) →
      ∀ m : ℕ, (m : ℝ) ≤ 2 * Y →
        ‖b ^ m * coefficientTail b f ⌊4 * Y⌋₊‖ < ε := by
  have hcut : Tendsto (fun Y : ℝ => ⌊4 * Y⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  filter_upwards [hcut.eventually (scaled_coefficientTail_uniform hb hC k hε),
    eventually_ge_atTop (0 : ℝ)] with Y hY hY0
  intro f hf m hm
  apply hY f hf m
  apply Nat.le_floor
  push_cast
  linarith

#print axioms polynomialSqrtTail_tendsto
#print axioms scaled_coefficientTail_norm_le
#print axioms scaled_coefficientTail_uniform
#print axioms real_scale_coefficientTail_uniform

end LambertDigits.Binary
