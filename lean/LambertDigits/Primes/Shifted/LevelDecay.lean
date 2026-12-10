import LambertDigits.Primes.Shifted.DivisorCounts

/-! # Uniform power decay of divisor-count levels

The auxiliary divisor cutoff is the ceiling of exp(sqrt(k)). This
turns the logarithmic multiples bound and the harmonic first moment
into a power bound for the whole tail count, uniformly in its cutoff.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Primes.Shifted

/-- `lem:rate-to-moment`: rounding the auxiliary cutoff
does not change its logarithmic scale.
-/
theorem ceil_exp_sqrt_bounds {v : ℝ} (hv : 1 ≤ v) :
    3 ≤ ⌈Real.exp (Real.sqrt v)⌉₊ ∧
      Real.sqrt v ≤ Real.log (⌈Real.exp (Real.sqrt v)⌉₊ : ℝ) ∧
      Real.log (⌈Real.exp (Real.sqrt v)⌉₊ : ℝ) ≤
        Real.sqrt v + Real.log 2 := by
  have hr : 1 ≤ Real.sqrt v := by
    simpa using Real.sqrt_le_sqrt hv
  have he2 : (2 : ℝ) < Real.exp (Real.sqrt v) := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    norm_num at h
    exact h.trans_le (Real.exp_le_exp.mpr hr)
  have hy : 3 ≤ ⌈Real.exp (Real.sqrt v)⌉₊ :=
    Nat.add_one_le_ceil_iff.mpr (by simpa using he2)
  have hlow := Real.log_le_log (Real.exp_pos (Real.sqrt v))
    (Nat.le_ceil (Real.exp (Real.sqrt v)))
  have hceil : (⌈Real.exp (Real.sqrt v)⌉₊ : ℝ) ≤
      2 * Real.exp (Real.sqrt v) := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos (Real.sqrt v)).le
    linarith
  have hypos : (0 : ℝ) < ⌈Real.exp (Real.sqrt v)⌉₊ := by exact_mod_cast (by omega : 0 < ⌈Real.exp (Real.sqrt v)⌉₊)
  have hu := Real.log_le_log hypos hceil
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hu
  rw [Real.log_exp] at hlow
  exact ⟨hy, hlow, by linarith⟩

/-- `lem:rate-to-moment`: the square-root quotient is the
negative half power.
-/
theorem sqrt_div_eq_neg_half {v : ℝ} (hv : 0 < v) :
    Real.sqrt v / v = v ^ (-(1 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one,
    ← Real.rpow_add hv]
  congr 1
  ring

/-- `lem:rate-to-moment`: the full divisor-tail levels have
a fixed power bound, independent of the tail cutoff and prefix.
-/
theorem tailLevelCount_power_bound {S : Set ℕ} {c : ℝ}
    (hc : 0 < c) (hS : HasMultiplesRate S c) :
    ∃ B : ℝ, 0 < B ∧ ∀ R X k : ℕ, 1 ≤ k →
      (tailLevelCount S R X k : ℝ) ≤
        B * (X : ℝ) * (k : ℝ) ^ (-(min c 1 / 2)) := by
  obtain ⟨C, hC, hrate⟩ := hS
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + 2 + Real.log 2, by positivity, ?_⟩
  intro R X k hk
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hkr
  let Y := ⌈Real.exp (Real.sqrt (k : ℝ))⌉₊
  obtain ⟨hY, hlower, hupper⟩ := ceil_exp_sqrt_bounds hkr
  have hr : 1 ≤ Real.sqrt (k : ℝ) := by simpa using Real.sqrt_le_sqrt hkr
  have hrootpos : 0 < Real.sqrt (k : ℝ) := by linarith
  have hlogpow : (Real.log (Y : ℝ)) ^ (-c) ≤ (k : ℝ) ^ (-c / 2) := by
    calc
      _ ≤ (Real.sqrt (k : ℝ)) ^ (-c) :=
        Real.rpow_le_rpow_of_nonpos hrootpos hlower (by linarith)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hkpos.le]
        congr 1
        ring
  have hshort : (1 + Real.log (Y : ℝ)) / (k : ℝ) ≤
      (2 + Real.log 2) * (k : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc
      _ ≤ ((2 + Real.log 2) * Real.sqrt (k : ℝ)) / k := by
        apply div_le_div_of_nonneg_right _ hkpos.le
        dsimp [Y]
        nlinarith
      _ = _ := by rw [mul_div_assoc, sqrt_div_eq_neg_half hkpos]
  have hp1 : (k : ℝ) ^ (-c / 2) ≤ (k : ℝ) ^ (-(min c 1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hkr (by linarith [min_le_left c 1])
  have hp2 : (k : ℝ) ^ (-(1 : ℝ) / 2) ≤ (k : ℝ) ^ (-(min c 1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hkr (by linarith [min_le_right c 1])
  have hsplit := tailLevelCount_le_split S R X Y (by omega : 0 < k)
  have hlarge := hrate X Y hY
  have hx : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  calc
    _ ≤ C * (X : ℝ) * (Real.log (Y : ℝ)) ^ (-c) +
        (X : ℝ) * ((1 + Real.log (Y : ℝ)) / k) := by
      have hsum : (tailLevelCount S R X k : ℝ) ≤
          C * (X : ℝ) * (Real.log (Y : ℝ)) ^ (-c) +
            (X : ℝ) * (1 + Real.log (Y : ℝ)) / k := by linarith
      exact hsum.trans_eq (by ring)
    _ ≤ C * (X : ℝ) * (k : ℝ) ^ (-c / 2) +
        (X : ℝ) * ((2 + Real.log 2) * (k : ℝ) ^ (-(1 : ℝ) / 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hlogpow (mul_nonneg hC.le hx))
        (mul_le_mul_of_nonneg_left hshort hx)
    _ ≤ C * (X : ℝ) * (k : ℝ) ^ (-(min c 1 / 2)) +
        (X : ℝ) * ((2 + Real.log 2) * (k : ℝ) ^ (-(min c 1 / 2))) :=
      add_le_add (mul_le_mul_of_nonneg_left hp1 (mul_nonneg hC.le hx))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp2 (by positivity)) hx)
    _ = _ := by ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.ceil_exp_sqrt_bounds
#print axioms LambertDigits.Primes.Shifted.sqrt_div_eq_neg_half
#print axioms LambertDigits.Primes.Shifted.tailLevelCount_power_bound
