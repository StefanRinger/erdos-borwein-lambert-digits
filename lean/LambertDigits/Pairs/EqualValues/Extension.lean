import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Prime
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LambertDigits.Arithmetic.Model.Mertens
import LambertDigits.Arithmetic.Model.Moment
import LambertDigits.Pairs.EqualValues.AnalyticThresholds
import LambertDigits.Pairs.EqualValues.Assumptions
import LambertDigits.Pairs.EqualValues.ArithmeticFactor
import LambertDigits.Pairs.EqualValues.Foundations
import LambertDigits.Pairs.EqualValues.LocalReduction
import LambertDigits.Pairs.EqualValues.PoissonFiber
import LambertDigits.Pairs.EqualValues.RoughSieve
import LambertDigits.Pairs.EqualValues.Decomposition

/-! # Equal-value pair estimates

Combined rough-sieve, divisor-weight, Poisson-fiber and band estimates.
-/

/-! ## Component LambertDigits.Pairs.EqualValues.RoughSieveSources
-/

/-!
# Actual sources and residual quotients in the two-form sieve

The sources lie in the unchanged interval [1,floor x]. The two
divisibilities determine one lcm residue class. The roughness condition
on the remainder uses strictly smaller primes: a prime factor equal
to y remains allowed.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues
open LambertDigits.Sieve.RelativeSieve

/-- No prime divisor lies below the real roughness threshold. -/
def roughAt (y : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℝ) < y → ¬ p ∣ n

/-- The exact source set in the logarithmic rough-sieve bound. -/
def roughSourceSet (x y : ℝ) (a b h : ℕ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun n => a ∣ n ∧ b ∣ n + h ∧
    roughAt y (n / a) ∧ roughAt y ((n + h) / b)

/-- The source period without an intermediate rational expression. -/
theorem lcm_eq_mul_div_gcd {a b : ℕ} (ha : 0 < a) :
    Nat.lcm a b = a * (b / Nat.gcd a b) := by
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  apply mul_left_cancel₀ hd.ne'
  calc
    Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
    _ = a * (Nat.gcd a b * (b / Nat.gcd a b)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
    _ = Nat.gcd a b * (a * (b / Nat.gcd a b)) := by ring

/-- Both slopes describe the same lcm period. -/
theorem lcm_eq_mul_div_gcd_right {a b : ℕ} (ha : 0 < a) :
    Nat.lcm a b = b * (a / Nat.gcd a b) := by
  rw [lcm_eq_mul_div_gcd ha]
  exact residual_period_comm a b (Nat.gcd a b)
    (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

/-- The two natural-number residual quotients are exactly the affine forms.
The index is n/lcm; the initial values come from the canonical residue
of the already existing source n0. -/
theorem source_residual_quotients {a b h n n0 : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (han : a ∣ n) (hbn : b ∣ n + h)
    (ha0 : a ∣ n0) (hb0 : b ∣ n0 + h) :
    n / a = (n0 % Nat.lcm a b) / a +
        (b / Nat.gcd a b) * (n / Nat.lcm a b) ∧
    (n + h) / b = (n0 % Nat.lcm a b + h) / b +
        (a / Nat.gcd a b) * (n / Nat.lcm a b) := by
  have hmod := common_residue_of_two_divisibilities a b h n n0 han ha0 hbn hb0
  have hrep := source_eq_residue_add_period_mul hmod
  have hr := residue_satisfies_divisibilities a b h n0 ha0 hb0
  have hl := lcm_eq_mul_div_gcd ha (b := b)
  have hl' := lcm_eq_mul_div_gcd_right ha (b := b)
  constructor
  · apply mul_left_cancel₀ ha.ne'
    calc
      a * (n / a) = n := Nat.mul_div_cancel' han
      _ = n0 % Nat.lcm a b + Nat.lcm a b * (n / Nat.lcm a b) := hrep
      _ = a * ((n0 % Nat.lcm a b) / a) +
          (a * (b / Nat.gcd a b)) * (n / Nat.lcm a b) := by
            rw [Nat.mul_div_cancel' hr.1, ← hl]
      _ = a * ((n0 % Nat.lcm a b) / a +
          (b / Nat.gcd a b) * (n / Nat.lcm a b)) := by ring
  · apply mul_left_cancel₀ hb.ne'
    calc
      b * ((n + h) / b) = n + h := Nat.mul_div_cancel' hbn
      _ = (n0 % Nat.lcm a b + h) + Nat.lcm a b * (n / Nat.lcm a b) := by
        omega
      _ = b * ((n0 % Nat.lcm a b + h) / b) +
          (b * (a / Nat.gcd a b)) * (n / Nat.lcm a b) := by
            rw [Nat.mul_div_cancel' hr.2, ← hl']
      _ = b * ((n0 % Nat.lcm a b + h) / b +
          (a / Nat.gcd a b) * (n / Nat.lcm a b)) := by ring

/-- Integer evaluation at the exact natural-number residual quotients. -/
theorem source_residual_values {a b h n n0 : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (han : a ∣ n) (hbn : b ∣ n + h)
    (ha0 : a ∣ n0) (hb0 : b ∣ n0 + h) :
    affineValue (residualSlopes a b (Nat.gcd a b))
      (residualStarts ((n0 % Nat.lcm a b) / a) ((n0 % Nat.lcm a b + h) / b))
      (n / Nat.lcm a b) 0 = (n / a : ℕ) ∧
    affineValue (residualSlopes a b (Nat.gcd a b))
      (residualStarts ((n0 % Nat.lcm a b) / a) ((n0 % Nat.lcm a b + h) / b))
      (n / Nat.lcm a b) 1 = ((n + h) / b : ℕ) := by
  have hh := source_residual_quotients ha hb han hbn ha0 hb0
  constructor
  · simp only [affineValue, residualSlopes, residualStarts, ↓reduceIte]
    exact_mod_cast hh.1.symm
  · simp only [affineValue, residualSlopes, residualStarts,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    exact_mod_cast hh.2.symm

/-- The initial values satisfy exactly the required shift equation. -/
theorem residual_starts_equation {a b h n0 : ℕ}
    (ha0 : a ∣ n0) (hb0 : b ∣ n0 + h) :
    a * ((n0 % Nat.lcm a b) / a) + h =
      b * ((n0 % Nat.lcm a b + h) / b) := by
  have hr := residue_satisfies_divisibilities a b h n0 ha0 hb0
  rw [Nat.mul_div_cancel' hr.1, Nat.mul_div_cancel' hr.2]

/-- Nonnegativity of the two-form sieve product. -/
theorem two_sieve_product_nonneg (P : Finset ℕ)
    (hP : ∀ p ∈ P, (2 : ℝ) ≤ p) :
    0 ≤ ∏ p ∈ P, (1 - (2 : ℝ) / p) := by
  apply prod_nonneg
  intro p hp
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) (hP p hp)
  exact sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by simpa using hP p hp))

/-- A finite rough sieve for the actual source set, still with the
unevaluated Euler product. No representative is assumed. -/
theorem roughSourceSet_upper_sieve (x y z : ℝ)
    (hx : 1 ≤ x) (hlog : 2 ≤ Real.log x) (hz : 1 ≤ z)
    (hzupper : z ≤ x ^ (1 / 144 : ℝ))
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ max 4 sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z)
    (hPy : ∀ p ∈ P, (p : ℝ) < y)
    (a b h : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hperiod : (Nat.lcm a b : ℝ) ≤ x)
    (havoid : ∀ p ∈ P, ¬p ∣ a ∧ ¬p ∣ b ∧ ¬p ∣ h) :
    ((roughSourceSet x y a b h).card : ℝ) ≤
      3 * (x / (Nat.lcm a b : ℝ)) * (∏ p ∈ P, (1 - (2 : ℝ) / p)) +
        x ^ (1 / 4 : ℝ) * (Real.log x) ^ 3 := by
  have hV : 0 ≤ ∏ p ∈ P, (1 - (2 : ℝ) / p) :=
    two_sieve_product_nonneg P (fun p hp => by
      have hp4 := (le_max_left _ _).trans_lt (hP p hp).2.1
      linarith)
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hl0 : 0 ≤ Real.log x := le_trans (by norm_num) hlog
  by_cases hS : (roughSourceSet x y a b h).Nonempty
  · obtain ⟨n0, hn0⟩ := hS
    have hzero := (mem_filter.mp hn0).2
    let u := (n0 % Nat.lcm a b) / a
    let v := (n0 % Nat.lcm a b + h) / b
    let hitFree : ℕ → Prop := fun j => ∀ p ∈ P, ∀ i : Fin 2,
      ¬(p : ℤ) ∣ affineValue (residualSlopes a b (Nat.gcd a b))
        (residualStarts u v) j i
    have hmap : ∀ n ∈ roughSourceSet x y a b h,
        n ≤ ⌊x⌋₊ ∧ Nat.ModEq (Nat.lcm a b) n n0 := by
      intro n hn
      have hn' := mem_filter.mp hn
      refine ⟨(mem_Icc.mp hn'.1).2, ?_⟩
      exact common_residue_of_two_divisibilities a b h n n0
        hn'.2.1 hzero.1 hn'.2.2.1 hzero.2.1
    have hrough : ∀ n ∈ roughSourceSet x y a b h, hitFree (n / Nat.lcm a b) := by
      intro n hn p hp i hd
      have hn' := (mem_filter.mp hn).2
      have hv := source_residual_values ha hb hn'.1 hn'.2.1 hzero.1 hzero.2.1
      fin_cases i
      · change (p : ℤ) ∣ affineValue (residualSlopes a b (Nat.gcd a b))
          (residualStarts ((n0 % Nat.lcm a b) / a)
            ((n0 % Nat.lcm a b + h) / b)) (n / Nat.lcm a b) 0 at hd
        rw [hv.1] at hd
        exact hn'.2.2.1 p (hP p hp).1 (hPy p hp) (by exact_mod_cast hd)
      · change (p : ℤ) ∣ affineValue (residualSlopes a b (Nat.gcd a b))
          (residualStarts ((n0 % Nat.lcm a b) / a)
            ((n0 % Nat.lcm a b + h) / b)) (n / Nat.lcm a b) 1 at hd
        rw [hv.2] at hd
        exact hn'.2.2.2 p (hP p hp).1 (hPy p hp) (by exact_mod_cast hd)
    have hc := source_card_le_index_filter (roughSourceSet x y a b h)
      ⌊x⌋₊ (Nat.lcm a b) n0 hmap hitFree hrough
    have hs := residual_pair_upper_sieve x z hx hlog hz hzupper P hP
      (⌊x⌋₊ / Nat.lcm a b + 1) a b (Nat.gcd a b) u v h
      (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
      (residual_starts_equation hzero.1 hzero.2.1) havoid
    have hcr : ((roughSourceSet x y a b h).card : ℝ) ≤
        (((range (⌊x⌋₊ / Nat.lcm a b + 1)).filter hitFree).card : ℝ) := by
      let J : Finset ℕ := @Finset.filter ℕ hitFree
        (fun n => Classical.propDecidable (hitFree n))
          (range (⌊x⌋₊ / Nat.lcm a b + 1))
      have hcR : ((roughSourceSet x y a b h).card : ℝ) ≤ (J.card : ℝ) :=
        Nat.cast_le.mpr hc
      have hJ : J = (range (⌊x⌋₊ / Nat.lcm a b + 1)).filter hitFree := by
        ext n
        simp only [J, mem_filter]
      rw [hJ] at hcR
      exact hcR
    have hindex := index_count_le_twice_real_length x (Nat.lcm a b)
      (Nat.lcm_pos ha hb) hperiod
    calc
      _ ≤ (3 / 2 : ℝ) * ((⌊x⌋₊ / Nat.lcm a b + 1 : ℕ) : ℝ) *
          (∏ p ∈ P, (1 - (2 : ℝ) / p)) +
            x ^ (1 / 4 : ℝ) * (Real.log x) ^ 3 := hcr.trans hs
      _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hindex (by norm_num : (0 : ℝ) ≤ 3 / 2)) hV
        convert hm using 1 <;> ring
  · have hempty := not_nonempty_iff_eq_empty.mp hS
    rw [hempty]
    simp only [card_empty, Nat.cast_zero]
    exact add_nonneg (mul_nonneg (by positivity) hV) (by positivity)

/-- The inverse lcm factor is exactly d/(ab). -/
theorem lcm_length_eq (x : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    x / (Nat.lcm a b : ℝ) =
      x * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
  have hl : (Nat.lcm a b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_pos ha hb).ne'
  have hab : (a : ℝ) * (b : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hb.ne')
  have hprod : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  apply (div_eq_div_iff hl hab).mpr
  rw [← hprod]
  ring

#check @LambertDigits.Pairs.EqualValues.roughSourceSet_upper_sieve
#print axioms roughSourceSet_upper_sieve

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.RoughSieveAnalysis
-/

/-!
# Uniform real thresholds and geometric rough-sieve comparisons

Every statement concerns all real x above one fixed threshold.
The absolute sieve error is absorbed using a single term of the
exponential series; no limit along selected scales is taken.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- A coarse explicit threshold for the logarithm of the source length. -/
def sieveErrorLogThreshold : ℝ := 720 * 12 ^ 6

/-- The sixth exponential-series term dominates the fifth logarithmic power. -/
theorem log_fifth_le_twelfth_rpow {x : ℝ} (hx : 0 < x)
    (hlog : sieveErrorLogThreshold ≤ Real.log x) :
    (Real.log x) ^ 5 ≤ x ^ (1 / 12 : ℝ) := by
  have hT : 0 < sieveErrorLogThreshold := by norm_num [sieveErrorLogThreshold]
  have ht : 0 ≤ Real.log x := (le_of_lt hT).trans hlog
  have he := Real.pow_div_factorial_le_exp (Real.log x / 12)
    (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 12)) 6
  norm_num [Nat.factorial] at he
  have hm : 0 ≤ (Real.log x - sieveErrorLogThreshold) * (Real.log x) ^ 5 :=
    mul_nonneg (sub_nonneg.mpr hlog) (pow_nonneg ht _)
  have heq : Real.exp (Real.log x / 12) = x ^ (1 / 12 : ℝ) := by
    rw [Real.rpow_def_of_pos hx]
    congr 1
    ring
  rw [heq] at he
  norm_num [sieveErrorLogThreshold] at hm
  nlinarith

/-- Exactly the absolute error of the two-form sieve is absorbed. -/
theorem sieve_error_absorbed {x : ℝ} (hx : 0 < x)
    (hlog : sieveErrorLogThreshold ≤ Real.log x) :
    x ^ (1 / 4 : ℝ) * (Real.log x) ^ 3 ≤
      x ^ (1 / 3 : ℝ) / (Real.log x) ^ 2 := by
  have ht : 0 < Real.log x :=
    lt_of_lt_of_le (by norm_num [sieveErrorLogThreshold]) hlog
  have hpow := log_fifth_le_twelfth_rpow hx hlog
  apply (le_div_iff₀ (pow_pos ht 2)).mpr
  calc
    x ^ (1 / 4 : ℝ) * (Real.log x) ^ 3 * (Real.log x) ^ 2 =
        x ^ (1 / 4 : ℝ) * (Real.log x) ^ 5 := by ring
    _ ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx.le _)
    _ = x ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hx]; norm_num

/-- The explicit threshold applies to all larger real source lengths. -/
theorem sieve_error_absorbed_above {x : ℝ}
    (hx : Real.exp sieveErrorLogThreshold ≤ x) :
    x ^ (1 / 4 : ℝ) * (Real.log x) ^ 3 ≤
      x ^ (1 / 3 : ℝ) / (Real.log x) ^ 2 := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hlog : sieveErrorLogThreshold ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos sieveErrorLogThreshold) hx
    simpa only [Real.log_exp] using hh
  exact sieve_error_absorbed hx0 hlog

/-- Truncating the sieve window loses at most a factor of 48 in the logarithm. -/
theorem log_min_sieve_cutoff {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hyupper : y ≤ x ^ (1 / 3 : ℝ)) :
    (1 / 48 : ℝ) * Real.log y ≤
      Real.log (min y (x ^ (1 / 144 : ℝ))) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy
  rcases le_total y (x ^ (1 / 144 : ℝ)) with hcut | hcut
  · rw [min_eq_left hcut]
    linarith
  · have hh := Real.log_le_log hy0 hyupper
    rw [Real.log_rpow hx0] at hh
    rw [min_eq_right hcut, Real.log_rpow hx0]
    linarith

/-- Small kernels give the required upper bound on the source period. -/
theorem lcm_le_two_thirds_rpow {x : ℝ} {a b : ℕ}
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (haX : (a : ℝ) ≤ x ^ (1 / 3 : ℝ))
    (hbX : (b : ℝ) ≤ x ^ (1 / 3 : ℝ)) :
    (Nat.lcm a b : ℝ) ≤ x ^ (2 / 3 : ℝ) := by
  have hl : Nat.lcm a b ≤ a * b :=
    Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd_mul a b)
  have hlr : (Nat.lcm a b : ℝ) ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast hl
  calc
    _ ≤ (a : ℝ) * (b : ℝ) := hlr
    _ ≤ x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) :=
      mul_le_mul haX hbX (Nat.cast_nonneg b) (Real.rpow_nonneg hx.le _)
    _ = x ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hx]; norm_num

/-- The enlarged index range has size at least x^(1/3). -/
theorem real_length_ge_one_third_rpow {x L : ℝ}
    (hx : 0 < x) (hL : 0 < L) (hLX : L ≤ x ^ (2 / 3 : ℝ)) :
    x ^ (1 / 3 : ℝ) ≤ x / L := by
  calc
    x ^ (1 / 3 : ℝ) = x ^ ((1 : ℝ) - 2 / 3) := by norm_num
    _ = x / x ^ (2 / 3 : ℝ) := by rw [Real.rpow_sub hx, Real.rpow_one]
    _ ≤ x / L := div_le_div_of_nonneg_left hx.le hL hLX

/-- Even after inserting the actual period and the smaller roughness
threshold, the absolute error remains bounded by the main scale. -/
theorem sieve_error_le_length_log {x y L : ℝ}
    (hx : 0 < x) (hy : 1 < y) (hyx : y ≤ x)
    (hL : 0 < L) (hLX : L ≤ x ^ (2 / 3 : ℝ))
    (hlog : sieveErrorLogThreshold ≤ Real.log x) :
    x ^ (1 / 4 : ℝ) * (Real.log x) ^ 3 ≤
      (x / L) / (Real.log y) ^ 2 := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hlogs := Real.log_le_log hy0 hyx
  have hlength := real_length_ge_one_third_rpow hx hL hLX
  calc
    _ ≤ x ^ (1 / 3 : ℝ) / (Real.log x) ^ 2 := sieve_error_absorbed hx hlog
    _ ≤ x ^ (1 / 3 : ℝ) / (Real.log y) ^ 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (pow_pos hlogy 2)
        (pow_le_pow_left₀ hlogy.le hlogs 2)
    _ ≤ (x / L) / (Real.log y) ^ 2 :=
      div_le_div_of_nonneg_right hlength (pow_nonneg hlogy.le _)

#check @LambertDigits.Pairs.EqualValues.sieve_error_absorbed_above
#check @LambertDigits.Pairs.EqualValues.sieve_error_le_length_log
#print axioms sieve_error_absorbed_above
#print axioms sieve_error_le_length_log

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.RoughSieveProduct
-/

/-!
# The two-form Euler product with excluded primes

The three reasons for exclusion are small primes, prime divisors of
the singularity parameter H, and the possible boundary prime p=z.
The last contributes at most one prime and costs at most two before
squaring. The Mertens upper bound is already established in the
existing Euler-product branch.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues
open PrimeGapNormality.Prime

/-- A fixed loss from the small primes up to w. -/
def sieveSmallPrimeFactor (w : ℝ) : ℝ :=
  ∏ p ∈ (⌊w⌋₊).primesLE, (p : ℝ) / ((p : ℝ) - 1)

/-- The open prime window actually used by the sieve. -/
def roughSievePrimes (w z : ℝ) (H : ℕ) : Finset ℕ :=
  ((⌊z⌋₊).primesLE).filter fun p =>
    w < (p : ℝ) ∧ (p : ℝ) < z ∧ ¬p ∣ H

theorem sieveSmallPrimeFactor_ge_one (w : ℝ) : 1 ≤ sieveSmallPrimeFactor w := by
  apply one_le_prod₀
  intro p hp
  exact ratio_ge_one (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le)

/-- The inverse single-prime mass is exactly the chosen Euler quotient. -/
theorem inverse_euler_factor_eq_ratio {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have hh : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hf : 1 - (p : ℝ)⁻¹ ≠ 0 := one_sub_inv_ne_zero hp
  field_simp [hp0, hp1, hf]
  <;> ring

/-- The two-form factor is bounded without loss by the squared single-prime mass. -/
theorem two_prime_factor_le_square (p : ℝ) :
    1 - 2 / p ≤ (1 - p⁻¹) ^ 2 := by
  simp only [div_eq_mul_inv]
  nlinarith [sq_nonneg p⁻¹]

private theorem ratio_le_three_masks (r : ℝ) (hr : 1 ≤ r)
    (A B C : Prop) [Decidable A] [Decidable B] [Decidable C]
    (hcover : A ∨ B ∨ C) :
    r ≤ (if A then r else 1) * (if B then r else 1) * (if C then r else 1) := by
  have hA : 1 ≤ if A then r else 1 := by split_ifs <;> first | exact hr | norm_num
  have hB : 1 ≤ if B then r else 1 := by split_ifs <;> first | exact hr | norm_num
  have hC : 1 ≤ if C then r else 1 := by split_ifs <;> first | exact hr | norm_num
  have hr0 := zero_le_one.trans hr
  rcases hcover with h | h | h
  · rw [if_pos h]
    exact (le_mul_of_one_le_right hr0 hB).trans
      (le_mul_of_one_le_right (mul_nonneg hr0 (zero_le_one.trans hB)) hC)
  · rw [if_pos h]
    exact (le_mul_of_one_le_left hr0 hA).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hA) hr0) hC)
  · rw [if_pos h]
    exact le_mul_of_one_le_left hr0 (one_le_mul_of_one_le_of_one_le hA hB)

/-- A finite family of excluded primes is controlled by the three
actual reasons for exclusion. -/
theorem excluded_prime_ratio_product_le (E : Finset ℕ) (w z : ℝ) (H : ℕ)
    (hE : ∀ p ∈ E, p.Prime) (hH : H ≠ 0)
    (hcover : ∀ p ∈ E, (p : ℝ) ≤ w ∨ p ∣ H ∨ (p : ℝ) = z) :
    (∏ p ∈ E, (p : ℝ) / ((p : ℝ) - 1)) ≤
      sieveSmallPrimeFactor w * primeRatio H * 2 := by
  let R : ℕ → ℝ := fun p => (p : ℝ) / ((p : ℝ) - 1)
  have hr1 : ∀ p ∈ E, 1 ≤ R p := fun p hp =>
    ratio_ge_one (by exact_mod_cast (hE p hp).two_le)
  have hr0 : ∀ p ∈ E, 0 ≤ R p := fun p hp => zero_le_one.trans (hr1 p hp)
  have hlow : (∏ p ∈ E.filter (fun p : ℕ => (p : ℝ) ≤ w), R p) ≤
      sieveSmallPrimeFactor w := by
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      have hp' := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hp'.2, hE p hp'.1⟩
    · intro p hp
      exact hr0 p (mem_filter.mp hp).1
    · intro p hp _
      exact ratio_ge_one (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le)
  have hdiv : (∏ p ∈ E.filter (fun p => p ∣ H), R p) ≤ primeRatio H := by
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      have hp' := mem_filter.mp hp
      exact (Nat.mem_primeFactors_of_ne_zero hH).mpr ⟨hE p hp'.1, hp'.2⟩
    · intro p hp
      exact hr0 p (mem_filter.mp hp).1
    · intro p hp _
      exact ratio_ge_one (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
  have hedgeCard : (E.filter (fun p : ℕ => (p : ℝ) = z)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have hh : (p : ℝ) = (q : ℝ) :=
      (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    exact_mod_cast hh
  have hedge : (∏ p ∈ E.filter (fun p : ℕ => (p : ℝ) = z), R p) ≤ 2 := by
    calc
      _ ≤ ∏ _p ∈ E.filter (fun p : ℕ => (p : ℝ) = z), (2 : ℝ) := by
        apply prod_le_prod₀
        · intro p hp
          exact hr0 p (mem_filter.mp hp).1
        · intro p hp
          exact ratio_le_two (by exact_mod_cast (hE p (mem_filter.mp hp).1).two_le)
      _ = (2 : ℝ) ^ (E.filter (fun p : ℕ => (p : ℝ) = z)).card := by rw [prod_const]
      _ ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hedgeCard
      _ = 2 := by norm_num
  have hlow0 : 0 ≤ sieveSmallPrimeFactor w :=
    zero_le_one.trans (sieveSmallPrimeFactor_ge_one w)
  have hratio0 : 0 ≤ primeRatio H := zero_le_one.trans (primeRatio_ge_one H)
  have hdiv0 : 0 ≤ ∏ p ∈ E.filter (fun p => p ∣ H), R p :=
    prod_nonneg (fun p hp => hr0 p (mem_filter.mp hp).1)
  have hedge0 : 0 ≤ ∏ p ∈ E.filter (fun p : ℕ => (p : ℝ) = z), R p :=
    prod_nonneg (fun p hp => hr0 p (mem_filter.mp hp).1)
  calc
    _ ≤ ∏ p ∈ E, (if (p : ℝ) ≤ w then R p else 1) *
        (if p ∣ H then R p else 1) * (if (p : ℝ) = z then R p else 1) :=
      prod_le_prod₀ hr0 (fun p hp => ratio_le_three_masks (R p) (hr1 p hp)
        ((p : ℝ) ≤ w) (p ∣ H) ((p : ℝ) = z) (hcover p hp))
    _ = (∏ p ∈ E.filter (fun p : ℕ => (p : ℝ) ≤ w), R p) *
        (∏ p ∈ E.filter (fun p => p ∣ H), R p) *
        (∏ p ∈ E.filter (fun p : ℕ => (p : ℝ) = z), R p) := by
      simp only [prod_mul_distrib, prod_filter]
    _ ≤ _ := mul_le_mul (mul_le_mul hlow hdiv hdiv0 hlow0) hedge hedge0
      (mul_nonneg hlow0 hratio0)

/-- Compared with Mertens, the open sieve window loses only the fixed
small-prime factor, the singular Euler quotient, and the exact boundary factor 4. -/
theorem rough_sieve_euler_product (w z : ℝ) (hz : 2 ≤ z) (H : ℕ) (hH : H ≠ 0) :
    (∏ p ∈ roughSievePrimes w z H, (1 - (2 : ℝ) / p)) ≤
      4 * sieveSmallPrimeFactor w ^ 2 * primeRatio H ^ 2 / (Real.log z) ^ 2 := by
  let Q := (⌊z⌋₊).primesLE
  let P := roughSievePrimes w z H
  let E := Q \ P
  let f : ℕ → ℝ := fun p => 1 - (p : ℝ)⁻¹
  let R : ℕ → ℝ := fun p => (p : ℝ) / ((p : ℝ) - 1)
  have hPQ : P ⊆ Q := filter_subset _ _
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hE : ∀ p ∈ E, p.Prime := fun p hp => hQ p (mem_sdiff.mp hp).1
  have hfQ : ∀ p ∈ Q, 0 < f p := fun p hp => one_sub_inv_pos (hQ p hp)
  have hcover : ∀ p ∈ E, (p : ℝ) ≤ w ∨ p ∣ H ∨ (p : ℝ) = z := by
    intro p hp
    have hpQ := (mem_sdiff.mp hp).1
    have hpP := (mem_sdiff.mp hp).2
    have hpzN : p ≤ ⌊z⌋₊ := Nat.le_of_mem_primesLE hpQ
    have hpzR : (p : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast hpzN
    have hpz : (p : ℝ) ≤ z := hpzR.trans (Nat.floor_le (by linarith))
    by_cases hl : w < (p : ℝ)
    · by_cases hr : (p : ℝ) < z
      · right
        left
        by_contra hd
        exact hpP (mem_filter.mpr ⟨hpQ, hl, hr, hd⟩)
      · right
        right
        exact le_antisymm hpz (le_of_not_gt hr)
    · exact Or.inl (le_of_not_gt hl)
  have hremoved := excluded_prime_ratio_product_le E w z H hE hH hcover
  have hEinv : (∏ p ∈ E, R p) = (∏ p ∈ E, f p)⁻¹ := by
    calc
      _ = ∏ p ∈ E, (f p)⁻¹ := by
        apply prod_congr rfl
        intro p hp
        exact (inverse_euler_factor_eq_ratio (hE p hp)).symm
      _ = _ := prod_inv_distrib _
  have hEnz : (∏ p ∈ E, f p) ≠ 0 :=
    (prod_pos (fun p hp => hfQ p (mem_sdiff.mp hp).1)).ne'
  have hdecomp : (∏ p ∈ P, f p) = (∏ p ∈ Q, f p) * (∏ p ∈ E, R p) := by
    rw [hEinv, ← div_eq_mul_inv]
    apply (eq_div_iff hEnz).mpr
    simpa only [mul_comm] using (Finset.prod_sdiff (f := f) hPQ)
  have hM : (∏ p ∈ Q, f p) ≤ 1 / Real.log z := eulerProd_le_inv_log hz
  have hlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hbase : (∏ p ∈ P, f p) ≤
      (1 / Real.log z) * (sieveSmallPrimeFactor w * primeRatio H * 2) := by
    rw [hdecomp]
    exact mul_le_mul hM hremoved
      (prod_nonneg (fun p hp => zero_le_one.trans
        (ratio_ge_one (by exact_mod_cast (hE p hp).two_le))))
      (by positivity)
  have hbase0 : 0 ≤ ∏ p ∈ P, f p :=
    prod_nonneg (fun p hp => (hfQ p (hPQ hp)).le)
  calc
    _ ≤ ∏ p ∈ P, (f p) ^ 2 := by
      apply prod_le_prod₀
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hQ p (hPQ hp)).two_le
        have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp2
        exact sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by simpa using hp2))
      · intro p hp
        exact two_prime_factor_le_square (p : ℝ)
    _ = (∏ p ∈ P, f p) ^ 2 := prod_pow P 2 f
    _ ≤ ((1 / Real.log z) * (sieveSmallPrimeFactor w * primeRatio H * 2)) ^ 2 :=
      pow_le_pow_left₀ hbase0 hbase 2
    _ = _ := by field_simp [hlog.ne']; ring

#check @LambertDigits.Pairs.EqualValues.rough_sieve_euler_product
#print axioms rough_sieve_euler_product

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.ArithmeticDivisors
-/

/-! # Divisibility and products of the singular Euler factor -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Pairs.EqualValues

theorem primeRatio_nonneg (n : ℕ) : 0 ≤ primeRatio n :=
  zero_le_one.trans (primeRatio_ge_one n)

theorem primeRatio_le_of_dvd {a n : ℕ} (hn : n ≠ 0) (han : a ∣ n) :
    primeRatio a ≤ primeRatio n := by
  unfold primeRatio
  apply prod_le_prod_of_subset_of_one_le₀ (Nat.primeFactors_mono han hn)
  · intro p hp
    exact zero_le_one.trans (ratio_ge_one
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le))
  · intro p hp _
    exact ratio_ge_one (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)

theorem primeRatio_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeRatio (a * b) ≤ primeRatio a * primeRatio b := by
  have hinter : (1 : ℝ) ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors,
      (p : ℝ) / ((p : ℝ) - 1) := by
    apply one_le_prod₀
    intro p hp
    exact ratio_ge_one (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).two_le)
  have h0 : (0 : ℝ) ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors,
      (p : ℝ) / ((p : ℝ) - 1) := by
    apply prod_nonneg
    intro p hp
    have hprime : p.Prime := by
      rcases mem_union.mp hp with hp | hp
      · exact Nat.prime_of_mem_primeFactors hp
      · exact Nat.prime_of_mem_primeFactors hp
    exact zero_le_one.trans (ratio_ge_one (by exact_mod_cast hprime.two_le))
  unfold primeRatio
  rw [Nat.primeFactors_mul ha hb]
  calc
    _ ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
        (∏ p ∈ a.primeFactors ∩ b.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hinter h0
    _ = _ := prod_union_inter

theorem primeRatio_mul_three_le {a b h : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hh : h ≠ 0) :
    primeRatio (a * b * h) ≤ primeRatio a * primeRatio b * primeRatio h := by
  exact (primeRatio_mul_le (mul_ne_zero ha hb) hh).trans
    (mul_le_mul_of_nonneg_right (primeRatio_mul_le ha hb) (primeRatio_nonneg h))

#check @LambertDigits.Pairs.EqualValues.primeRatio_mul_le
#check @LambertDigits.Pairs.EqualValues.primeRatio_mul_three_le
#print axioms primeRatio_mul_le
#print axioms primeRatio_mul_three_le
end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.RoughSieveCompletion
-/

/-!
# Completion of the logarithmic rough-sieve bound

This is the source form of (3.1) in the written EPS proof.
The constant and real threshold are explicit and simultaneously valid
for all allowed kernels, gaps, and roughness thresholds.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues
open LambertDigits.Sieve.RelativeSieve

/-- The common real threshold of the rough sieve. -/
def roughSieveThreshold : ℝ := Real.exp sieveErrorLogThreshold

/-- An absolute constant including the fixed small sieve primes. -/
def roughSieveConstant : ℝ :=
  27648 * sieveSmallPrimeFactor (max 4 sieveThreshold) ^ 2 + 1

theorem roughSieveThreshold_ge_eight : 8 ≤ roughSieveThreshold := by
  have h := Real.add_one_le_exp sieveErrorLogThreshold
  have hT : 8 ≤ sieveErrorLogThreshold := by norm_num [sieveErrorLogThreshold]
  unfold roughSieveThreshold
  linarith

theorem roughSieveConstant_pos : 0 < roughSieveConstant := by
  unfold roughSieveConstant
  positivity

/-- The exact logarithmic two-form rough-sieve bound, in Euler-quotient form.
The two residual factors are actually counted at all sources 1≤n≤floor x;
the upper prime boundary in the roughness condition is strict. -/
theorem roughSourceSet_logarithmic (x y : ℝ) (a b h : ℕ)
    (hx : roughSieveThreshold ≤ x) (hy : 2 ≤ y)
    (hyX : y ≤ x ^ (1 / 3 : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (haX : (a : ℝ) ≤ x ^ (1 / 3 : ℝ))
    (hbX : (b : ℝ) ≤ x ^ (1 / 3 : ℝ)) :
    ((roughSourceSet x y a b h).card : ℝ) ≤
      roughSieveConstant *
        (x * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ))) *
        primeRatio a ^ 2 * primeRatio b ^ 2 * primeRatio h ^ 2 /
          (Real.log y) ^ 2 := by
  have hx8 : 8 ≤ x := roughSieveThreshold_ge_eight.trans hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogT : sieveErrorLogThreshold ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos sieveErrorLogThreshold) hx
    simpa only [Real.log_exp] using h
  have hT144 : (144 : ℝ) ≤ sieveErrorLogThreshold := by
    norm_num [sieveErrorLogThreshold]
  have hlog144 : (144 : ℝ) ≤ Real.log x := hT144.trans hlogT
  have hlog2 : 2 ≤ Real.log x := by linarith
  have hcut2 : (2 : ℝ) ≤ x ^ (1 / 144 : ℝ) := by
    apply (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2)
      (Real.rpow_pos_of_pos hx0 (1 / 144 : ℝ))).mp
    rw [Real.log_rpow hx0]
    have htwo : Real.log (2 : ℝ) ≤ 1 := by
      have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at ht ⊢
      exact ht
    linarith
  let w : ℝ := max 4 sieveThreshold
  let z : ℝ := min y (x ^ (1 / 144 : ℝ))
  let H : ℕ := a * b * h
  let P : Finset ℕ := roughSievePrimes w z H
  let W : ℝ := primeRatio a * primeRatio b * primeRatio h
  have hH : H ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hh.ne'
  have hz2 : 2 ≤ z := le_min hy hcut2
  have hz1 : 1 ≤ z := by linarith
  have hzupper : z ≤ x ^ (1 / 144 : ℝ) := min_le_right _ _
  have hP : ∀ p ∈ P, p.Prime ∧ max 4 sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z := by
    intro p hp
    have hp' := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE hp'.1, hp'.2.1, hp'.2.2.1.le⟩
  have hPy : ∀ p ∈ P, (p : ℝ) < y := by
    intro p hp
    exact (mem_filter.mp hp).2.2.1.trans_le (min_le_left _ _)
  have havoid : ∀ p ∈ P, ¬p ∣ a ∧ ¬p ∣ b ∧ ¬p ∣ h := by
    intro p hp
    have hnot := (mem_filter.mp hp).2.2.2
    refine ⟨?_, ?_, ?_⟩
    · intro hd
      exact hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd b) h)
    · intro hd
      exact hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd a) h)
    · intro hd
      exact hnot (dvd_mul_of_dvd_right hd (a * b))
  have hL0 : (0 : ℝ) < Nat.lcm a b := Nat.cast_pos.mpr (Nat.lcm_pos ha hb)
  have hLcap : (Nat.lcm a b : ℝ) ≤ x ^ (2 / 3 : ℝ) :=
    lcm_le_two_thirds_rpow hx0 ha hb haX hbX
  have hpowX : x ^ (2 / 3 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hLX : (Nat.lcm a b : ℝ) ≤ x := hLcap.trans hpowX
  have hs := roughSourceSet_upper_sieve x y z hx1 hlog2 hz1 hzupper P hP hPy
    a b h ha hb hLX havoid
  have hV := rough_sieve_euler_product w z hz2 H hH
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogcut : (1 / 48 : ℝ) * Real.log y ≤ Real.log z :=
    log_min_sieve_cutoff hx1 (by linarith) hyX
  have hscale : Real.log y ≤ 48 * Real.log z := by linarith
  have hinv : (1 : ℝ) / (Real.log z) ^ 2 ≤ 2304 / (Real.log y) ^ 2 := by
    apply (div_le_div_iff₀ (pow_pos hlogz 2) (pow_pos hlogy 2)).mpr
    have hsq := pow_le_pow_left₀ hlogy.le hscale 2
    nlinarith
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (primeRatio_ge_one a) (primeRatio_ge_one b))
      (primeRatio_ge_one h)
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hWsq : 1 ≤ W ^ 2 := one_le_pow₀ hW1
  have hRatio : primeRatio H ≤ W := primeRatio_mul_three_le ha.ne' hb.ne' hh.ne'
  have hRatioSq : primeRatio H ^ 2 ≤ W ^ 2 :=
    pow_le_pow_left₀ (primeRatio_nonneg H) hRatio 2
  have hVR : (∏ p ∈ P, (1 - (2 : ℝ) / p)) ≤
      4 * sieveSmallPrimeFactor w ^ 2 * W ^ 2 / (Real.log z) ^ 2 := by
    exact hV.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRatioSq (by positivity)) (sq_nonneg _))
  have hVy : (∏ p ∈ P, (1 - (2 : ℝ) / p)) ≤
      9216 * sieveSmallPrimeFactor w ^ 2 * W ^ 2 / (Real.log y) ^ 2 := by
    calc
      _ ≤ 4 * sieveSmallPrimeFactor w ^ 2 * W ^ 2 / (Real.log z) ^ 2 := hVR
      _ = (4 * sieveSmallPrimeFactor w ^ 2 * W ^ 2) *
          (1 / (Real.log z) ^ 2) := by ring
      _ ≤ (4 * sieveSmallPrimeFactor w ^ 2 * W ^ 2) *
          (2304 / (Real.log y) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  have hyx : y ≤ x := by
    have hh : x ^ (1 / 3 : ℝ) ≤ x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    exact hyX.trans hh
  have herror := sieve_error_le_length_log hx0 (by linarith : 1 < y) hyx
    hL0 hLcap hlogT
  have hlen0 : 0 ≤ x / (Nat.lcm a b : ℝ) := div_nonneg hx0.le hL0.le
  have herrorW : x ^ (1 / 4 : ℝ) * (Real.log x) ^ 3 ≤
      (x / (Nat.lcm a b : ℝ)) * W ^ 2 / (Real.log y) ^ 2 := by
    exact herror.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hlen0 hWsq) (sq_nonneg _))
  calc
    _ ≤ 3 * (x / (Nat.lcm a b : ℝ)) * (∏ p ∈ P, (1 - (2 : ℝ) / p)) +
        x ^ (1 / 4 : ℝ) * (Real.log x) ^ 3 := hs
    _ ≤ 3 * (x / (Nat.lcm a b : ℝ)) *
        (9216 * sieveSmallPrimeFactor w ^ 2 * W ^ 2 / (Real.log y) ^ 2) +
        (x / (Nat.lcm a b : ℝ)) * W ^ 2 / (Real.log y) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hVy (by positivity)) herrorW
    _ = (27648 * sieveSmallPrimeFactor w ^ 2 + 1) *
        (x / (Nat.lcm a b : ℝ)) * W ^ 2 / (Real.log y) ^ 2 := by ring
    _ = _ := by
      rw [lcm_length_eq x ha hb]
      dsimp [roughSieveConstant, w, W]
      ring

/-- Existence form with the same quantifiers as (3.1), with no new sieve input. -/
theorem exists_roughSourceSet_logarithmic :
    ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, 8 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ y : ℝ, 2 ≤ y → y ≤ x ^ (1 / 3 : ℝ) →
      ∀ a b h : ℕ, 0 < a → 0 < b → 0 < h →
        (a : ℝ) ≤ x ^ (1 / 3 : ℝ) → (b : ℝ) ≤ x ^ (1 / 3 : ℝ) →
      ((roughSourceSet x y a b h).card : ℝ) ≤
        C * (x * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ))) *
          primeRatio a ^ 2 * primeRatio b ^ 2 * primeRatio h ^ 2 /
            (Real.log y) ^ 2 := by
  refine ⟨roughSieveConstant, roughSieveConstant_pos,
    roughSieveThreshold, roughSieveThreshold_ge_eight, ?_⟩
  intro x hx y hy hyX a b h ha hb hh haX hbX
  exact roughSourceSet_logarithmic x y a b h hx hy hyX ha hb hh haX hbX

#check @LambertDigits.Pairs.EqualValues.roughSourceSet_logarithmic
#check @LambertDigits.Pairs.EqualValues.exists_roughSourceSet_logarithmic
#print axioms exists_roughSourceSet_logarithmic

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.SmoothPrefix
-/

/-!
# The maximal prefix of the ordered prime-factor list

Prime factors are used with multiplicity in the increasing list supplied
by Mathlib. The prefix factor and remainder need not be coprime.
Consequently, only the correct difference bound for the number of
distinct prime factors is established, with no false additivity claim.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

theorem omega_primeFactors_card (n : ℕ) : LambertDigits.Arithmetic.Model.omega n = n.primeFactors.card := by
  simp only [LambertDigits.Arithmetic.Model.omega, ArithmeticFunction.cardDistinctFactors_apply,
    Nat.primeFactors, List.card_toFinset]

theorem omega_le_of_dvd {a n : ℕ} (hn : n ≠ 0) (ha : a ∣ n) :
    LambertDigits.Arithmetic.Model.omega a ≤ LambertDigits.Arithmetic.Model.omega n := by
  rw [omega_primeFactors_card, omega_primeFactors_card]
  exact card_le_card (Nat.primeFactors_mono ha hn)

theorem omega_mul_le {a u : ℕ} (ha : a ≠ 0) (hu : u ≠ 0) :
    LambertDigits.Arithmetic.Model.omega (a * u) ≤ LambertDigits.Arithmetic.Model.omega a + LambertDigits.Arithmetic.Model.omega u := by
  simp only [omega_primeFactors_card, Nat.primeFactors_mul ha hu]
  exact card_union_le _ _

/-- Both bounds hold without coprimality of the two factors. -/
theorem omega_mul_increment {a u : ℕ} (ha : a ≠ 0) (hu : u ≠ 0) :
    LambertDigits.Arithmetic.Model.omega a ≤ LambertDigits.Arithmetic.Model.omega (a * u) ∧
      LambertDigits.Arithmetic.Model.omega (a * u) - LambertDigits.Arithmetic.Model.omega a ≤ LambertDigits.Arithmetic.Model.omega u := by
  have hlo := omega_le_of_dvd (mul_ne_zero ha hu) (show a ∣ a * u from ⟨u, rfl⟩)
  have hhi := omega_mul_le ha hu
  exact ⟨hlo, by omega⟩

/-- The actual product of a prefix, with multiplicity. -/
def prefixFactor (n r : ℕ) : ℕ := (n.primeFactorsList.take r).prod

/-- The product of the remaining increasing prime-factor list. -/
def remainingFactor (n r : ℕ) : ℕ := (n.primeFactorsList.drop r).prod

theorem prefixFactor_mul_remainingFactor {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    prefixFactor n r * remainingFactor n r = n := by
  simpa only [prefixFactor, remainingFactor, Nat.prod_primeFactorsList hn] using
    List.prod_take_mul_prod_drop n.primeFactorsList r

theorem prefixFactor_remainingFactor_ne_zero {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    prefixFactor n r ≠ 0 ∧ remainingFactor n r ≠ 0 := by
  have hh := prefixFactor_mul_remainingFactor hn r
  constructor
  · intro hz
    rw [hz, zero_mul] at hh
    exact hn hh.symm
  · intro hz
    rw [hz, mul_zero] at hh
    exact hn hh.symm

theorem prefixFactor_omega_increment {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    LambertDigits.Arithmetic.Model.omega (prefixFactor n r) ≤ LambertDigits.Arithmetic.Model.omega n ∧
      LambertDigits.Arithmetic.Model.omega n - LambertDigits.Arithmetic.Model.omega (prefixFactor n r) ≤
        LambertDigits.Arithmetic.Model.omega (remainingFactor n r) := by
  obtain ⟨ha, hu⟩ := prefixFactor_remainingFactor_ne_zero hn r
  simpa only [prefixFactor_mul_remainingFactor hn r] using omega_mul_increment ha hu

/-- Data of the longest admissible prefix. The threshold is initially
arbitrary; the written proof uses `T = x^(1/3)`. -/
structure SmoothPrefix (n : ℕ) (T : ℝ) where
  index : ℕ
  index_lt : index < n.primeFactorsList.length
  prefix_le : (prefixFactor n index : ℝ) ≤ T
  next_gt : T < ((prefixFactor n index * n.primeFactorsList[index]'index_lt : ℕ) : ℝ)
  maximal : ∀ j : ℕ, j ≤ n.primeFactorsList.length → (prefixFactor n j : ℝ) ≤ T → j ≤ index

/-- The finite maximal choice also gives threshold crossing at the next
prime factor. No sequence of scales is selected. -/
theorem exists_smoothPrefix {n : ℕ} (hn : n ≠ 0) {T : ℝ}
    (hT : 1 ≤ T) (hnT : T < (n : ℝ)) : Nonempty (SmoothPrefix n T) := by
  let S : Finset ℕ := (range (n.primeFactorsList.length + 1)).filter
    fun r => (prefixFactor n r : ℝ) ≤ T
  have hS : S.Nonempty := by
    refine ⟨0, ?_⟩
    simp [S, prefixFactor, hT]
  let r := S.max' hS
  have hrmem : r ∈ S := max'_mem S hS
  have hbound : (prefixFactor n r : ℝ) ≤ T := (mem_filter.mp hrmem).2
  have hrle : r ≤ n.primeFactorsList.length := by
    have hh := mem_range.mp (mem_filter.mp hrmem).1
    omega
  have hrlt : r < n.primeFactorsList.length := by
    by_contra hnot
    have heq : r = n.primeFactorsList.length := by omega
    have hnle : (n : ℝ) ≤ T := by
      simpa only [heq, prefixFactor, List.take_length, Nat.prod_primeFactorsList hn] using hbound
    linarith
  have hmax : ∀ j : ℕ, j ≤ n.primeFactorsList.length →
      (prefixFactor n j : ℝ) ≤ T → j ≤ r := by
    intro j hj hval
    apply S.le_max' j
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hval⟩
  have hnext : T < (prefixFactor n (r + 1) : ℝ) := by
    by_contra hnot
    have hh := hmax (r + 1) (by omega) (le_of_not_gt hnot)
    omega
  have hcross : T < ((prefixFactor n r * n.primeFactorsList[r]'hrlt : ℕ) : ℝ) := by
    simpa only [prefixFactor, List.prod_take_succ n.primeFactorsList r hrlt] using hnext
  exact ⟨⟨r, hrlt, hbound, hcross, hmax⟩⟩

/-- The next factor is prime and is the smallest factor in the remaining
ordered part of the list. Repetitions are explicitly allowed. -/
theorem nextPrime_is_smallest {n r : ℕ} (hr : r < n.primeFactorsList.length) :
    (n.primeFactorsList[r]'hr).Prime ∧
      ∀ j : ℕ, ∀ hj : j < n.primeFactorsList.length,
        r ≤ j → n.primeFactorsList[r]'hr ≤ n.primeFactorsList[j]'hj := by
  constructor
  · apply Nat.prime_of_mem_primeFactorsList
    exact List.getElem_mem _
  · intro j hj hrj
    exact (Nat.primeFactorsList_sorted n).getElem_le_getElem_of_le (hi := hr) (hj := hj) hrj

theorem nextPrime_dvd_remainingFactor {n r : ℕ} (hr : r < n.primeFactorsList.length) :
    n.primeFactorsList[r]'hr ∣ remainingFactor n r := by
  unfold remainingFactor
  rw [List.drop_eq_getElem_cons hr, List.prod_cons]
  exact ⟨(n.primeFactorsList.drop (r + 1)).prod, rfl⟩

#check @LambertDigits.Pairs.EqualValues.exists_smoothPrefix
#check @LambertDigits.Pairs.EqualValues.prefixFactor_omega_increment
#print axioms exists_smoothPrefix
#print axioms prefixFactor_omega_increment

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.Coefficients
-/

/-! # Finite elementary symmetric coefficients

The coefficient step in Section of the written EPS proof is established
purely finitely: for nonnegative weights, the coefficient of order `j`
is at most the `j`-th power of their sum divided by `j!`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

variable {ι : Type*} [DecidableEq ι]

/-- Sum of products over all `j`-element subsets. -/
def elementaryCoefficient (P : Finset ι) (c : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ s ∈ P.powersetCard j, ∏ p ∈ s, c p

@[simp] theorem elementaryCoefficient_zero (P : Finset ι) (c : ι → ℝ) :
    elementaryCoefficient P c 0 = 1 := by
  simp [elementaryCoefficient]

@[simp] theorem elementaryCoefficient_empty_succ (c : ι → ℝ) (j : ℕ) :
    elementaryCoefficient ∅ c (j + 1) = 0 := by
  have he : (∅ : Finset ι).powersetCard (j + 1) = ∅ := by simp
  simp [elementaryCoefficient, he]

theorem elementaryCoefficient_nonneg (P : Finset ι) (c : ι → ℝ)
    (hc : ∀ p ∈ P, 0 ≤ c p) (j : ℕ) :
    0 ≤ elementaryCoefficient P c j := by
  apply Finset.sum_nonneg
  intro s hs
  apply Finset.prod_nonneg
  intro p hp
  exact hc p ((Finset.mem_powersetCard.mp hs).1 hp)

/-- Pascal decomposition according to the newly inserted element. -/
theorem elementaryCoefficient_insert {P : Finset ι} {p : ι} (hp : p ∉ P)
    (c : ι → ℝ) (j : ℕ) :
    elementaryCoefficient (insert p P) c (j + 1) =
      elementaryCoefficient P c (j + 1) + c p * elementaryCoefficient P c j := by
  have hdisj : Disjoint (P.powersetCard (j + 1))
      ((P.powersetCard j).image (insert p)) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht
    exact hp ((Finset.mem_powersetCard.mp hs).1 (Finset.mem_insert_self p t))
  have hinj : Set.InjOn (insert p) (↑(P.powersetCard j) : Set (Finset ι)) := by
    intro s hs t ht hst
    have hps : p ∉ s := fun h => hp ((Finset.mem_powersetCard.mp hs).1 h)
    have hpt : p ∉ t := fun h => hp ((Finset.mem_powersetCard.mp ht).1 h)
    have hh := congrArg (fun u : Finset ι => u.erase p) hst
    simpa [hps, hpt] using hh
  unfold elementaryCoefficient
  rw [Finset.powersetCard_succ_insert hp, Finset.sum_union hdisj,
    Finset.sum_image hinj]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.prod_insert
  exact fun h => hp ((Finset.mem_powersetCard.mp hs).1 h)

/-- An actual local coefficient estimate, without a Rankin loss. -/
theorem factorial_mul_elementaryCoefficient_le (P : Finset ι) (c : ι → ℝ)
    (hc : ∀ p ∈ P, 0 ≤ c p) (j : ℕ) :
    (j.factorial : ℝ) * elementaryCoefficient P c j ≤ (∑ p ∈ P, c p) ^ j := by
  revert hc j
  induction P using Finset.induction_on with
  | empty =>
      intro hc j
      cases j with
      | zero => simp
      | succ j => simp
  | @insert p P hp ih =>
      intro hc j
      have hp0 : 0 ≤ c p := hc p (Finset.mem_insert_self p P)
      have hcP : ∀ q ∈ P, 0 ≤ c q :=
        fun q hq => hc q (Finset.mem_insert_of_mem hq)
      have hS0 : 0 ≤ ∑ q ∈ P, c q := Finset.sum_nonneg hcP
      cases j with
      | zero => simp
      | succ j =>
          calc
            ((j + 1).factorial : ℝ) *
                elementaryCoefficient (insert p P) c (j + 1) =
                ((j + 1).factorial : ℝ) * elementaryCoefficient P c (j + 1) +
                  ((j : ℝ) + 1) * c p *
                    ((j.factorial : ℝ) * elementaryCoefficient P c j) := by
              rw [elementaryCoefficient_insert hp]
              simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              ring
            _ ≤ (∑ q ∈ P, c q) ^ (j + 1) +
                ((j : ℝ) + 1) * c p * (∑ q ∈ P, c q) ^ j := by
              exact add_le_add (ih hcP (j + 1))
                (mul_le_mul_of_nonneg_left (ih hcP j) (by positivity))
            _ ≤ ((∑ q ∈ P, c q) + c p) ^ (j + 1) := by
              have hh := pow_add_mul_le_add_pow hS0
                (show 0 ≤ 2 * (∑ q ∈ P, c q) + c p by positivity) (j + 1)
              simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
                mul_assoc, mul_left_comm, mul_comm] using hh
            _ = (∑ q ∈ insert p P, c q) ^ (j + 1) := by
              rw [Finset.sum_insert hp, add_comm]

/-- Majorization by an unnormalized Poisson coefficient. -/
theorem elementaryCoefficient_le_pow_div_factorial
    (P : Finset ι) (c : ι → ℝ) (Q : ℝ)
    (hc : ∀ p ∈ P, 0 ≤ c p) (_hQ : 0 ≤ Q)
    (hsum : ∑ p ∈ P, c p ≤ Q) (j : ℕ) :
    elementaryCoefficient P c j ≤ Q ^ j / (j.factorial : ℝ) := by
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  apply (le_div_iff₀ hfac).mpr
  calc
    elementaryCoefficient P c j * (j.factorial : ℝ) =
        (j.factorial : ℝ) * elementaryCoefficient P c j := mul_comm _ _
    _ ≤ (∑ p ∈ P, c p) ^ j := factorial_mul_elementaryCoefficient_le P c hc j
    _ ≤ Q ^ j := pow_le_pow_left₀ (Finset.sum_nonneg hc) hsum j

#print axioms elementaryCoefficient_le_pow_div_factorial
#check elementaryCoefficient_le_pow_div_factorial

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.WeightedCoefficients
-/

/-!
# Weighted prime-factor coefficients

Finite Euler products are split into the prime divisors of a fixed
number `d` and the remaining primes. Only the latter group contributes
to the coefficient index. This is the combinatorial step in (4.6)/(4.7)
of the written proof; the later identification with a sum over smooth
natural numbers is explicitly separate.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

variable {ι : Type*} [DecidableEq ι]

/-- Exactly `j` selected elements lie outside `D`.
Elements in `D` may be chosen independently. -/
def restrictedSupportCoefficient (P D : Finset ι) (c : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ s ∈ P.powerset.filter (fun s => (s \ D).card = j), ∏ p ∈ s, c p

private theorem support_union_parts (s D : Finset ι) :
    (s ∩ D) ∪ (s \ D) = s := by
  ext p
  by_cases hp : p ∈ D <;> simp [hp]

private theorem support_parts_of_split {P D b g : Finset ι}
    (hb : b ⊆ P ∩ D) (hg : g ⊆ P \ D) :
    (b ∪ g) ∩ D = b ∧ (b ∪ g) \ D = g := by
  constructor
  · ext p
    constructor
    · intro hp
      obtain ⟨hpu, hpD⟩ := Finset.mem_inter.mp hp
      rcases Finset.mem_union.mp hpu with hpB | hpG
      · exact hpB
      · exact False.elim ((Finset.mem_sdiff.mp (hg hpG)).2 hpD)
    · intro hp
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ hp, (Finset.mem_inter.mp (hb hp)).2⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨hpu, hpD⟩ := Finset.mem_sdiff.mp hp
      rcases Finset.mem_union.mp hpu with hpB | hpG
      · exact False.elim (hpD (Finset.mem_inter.mp (hb hpB)).2)
      · exact hpG
    · intro hp
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ hp, (Finset.mem_sdiff.mp (hg hp)).2⟩

/-- Exact separation of common prime divisors: they contribute an
Euler factor, while only the remaining primes determine the index `j`. -/
theorem restrictedSupportCoefficient_eq (P D : Finset ι) (c : ι → ℝ) (j : ℕ) :
    restrictedSupportCoefficient P D c j =
      (∏ p ∈ P ∩ D, (1 + c p)) * elementaryCoefficient (P \ D) c j := by
  have hsum : restrictedSupportCoefficient P D c j =
      ∑ bg ∈ (P ∩ D).powerset ×ˢ (P \ D).powersetCard j,
        (∏ p ∈ bg.1, c p) * ∏ p ∈ bg.2, c p := by
    unfold restrictedSupportCoefficient
    refine Finset.sum_bij'
      (fun s _ => (s ∩ D, s \ D)) (fun bg _ => bg.1 ∪ bg.2) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsP, hsJ⟩ := Finset.mem_filter.mp hs
      have hsub : s ⊆ P := Finset.mem_powerset.mp hsP
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro p hp
        exact Finset.mem_inter.mpr
          ⟨hsub (Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hp).2⟩
      · apply Finset.mem_powersetCard.mpr
        refine ⟨?_, hsJ⟩
        intro p hp
        exact Finset.mem_sdiff.mpr
          ⟨hsub (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
    · intro bg hbg
      obtain ⟨hb, hg⟩ := Finset.mem_product.mp hbg
      have hbP := Finset.mem_powerset.mp hb
      obtain ⟨hgP, hgc⟩ := Finset.mem_powersetCard.mp hg
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro p hp
        rcases Finset.mem_union.mp hp with hpB | hpG
        · exact (Finset.mem_inter.mp (hbP hpB)).1
        · exact (Finset.mem_sdiff.mp (hgP hpG)).1
      · rw [(support_parts_of_split hbP hgP).2]
        exact hgc
    · intro s hs
      exact support_union_parts s D
    · intro bg hbg
      obtain ⟨hb, hg⟩ := Finset.mem_product.mp hbg
      have hh := support_parts_of_split (Finset.mem_powerset.mp hb)
        (Finset.mem_powersetCard.mp hg).1
      exact Prod.ext hh.1 hh.2
    · intro s hs
      have hd : Disjoint (s ∩ D) (s \ D) := by
        apply Finset.disjoint_left.mpr
        intro p hp hq
        exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_inter.mp hp).2
      calc
        (∏ p ∈ s, c p) = ∏ p ∈ (s ∩ D) ∪ (s \ D), c p := by
          rw [support_union_parts]
        _ = _ := Finset.prod_union hd
  rw [hsum, Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.prod_one_add]
  rfl

/-- Local mass bounds give a factorial fiber bound.
The hypotheses concern individual weights and their first sum. -/
theorem restrictedSupportCoefficient_le
    (P D : Finset ι) (c U : ι → ℝ) (Q : ℝ)
    (hc : ∀ p ∈ P, 0 ≤ c p) (hQ : 0 ≤ Q)
    (hbad : ∀ p ∈ P ∩ D, 1 + c p ≤ U p)
    (hsum : ∑ p ∈ P \ D, c p ≤ Q) (j : ℕ) :
    restrictedSupportCoefficient P D c j ≤
      (∏ p ∈ P ∩ D, U p) * (Q ^ j / (j.factorial : ℝ)) := by
  rw [restrictedSupportCoefficient_eq]
  have hgood : ∀ p ∈ P \ D, 0 ≤ c p :=
    fun p hp => hc p (Finset.mem_sdiff.mp hp).1
  have hprod : (∏ p ∈ P ∩ D, (1 + c p)) ≤ ∏ p ∈ P ∩ D, U p := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have hp0 := hc p (Finset.mem_inter.mp hp).1
      linarith
    · exact hbad
  have hU : 0 ≤ ∏ p ∈ P ∩ D, U p := by
    apply Finset.prod_nonneg
    intro p hp
    have hp0 := hc p (Finset.mem_inter.mp hp).1
    have hh := hbad p hp
    linarith
  exact mul_le_mul hprod
    (elementaryCoefficient_le_pow_div_factorial (P \ D) c Q hgood hQ hsum j)
    (elementaryCoefficient_nonneg (P \ D) c hgood j) hU

/-- The multiplicative weight `n / φ(n)^2` arising in the rough sieve. -/
def epsTotientWeight (n : ℕ) : ℝ := (n : ℝ) / (n.totient : ℝ) ^ 2

theorem epsTotientWeight_nonneg (n : ℕ) : 0 ≤ epsTotientWeight n := by
  unfold epsTotientWeight
  positivity

/-- Positive prime powers form a geometric sequence. -/
theorem epsTotientWeight_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    epsTotientWeight (p ^ (e + 1)) =
      (p : ℝ) / ((p : ℝ) - 1) ^ 2 * ((p : ℝ)⁻¹) ^ e := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have hh : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  unfold epsTotientWeight
  rw [Nat.totient_prime_pow_succ hp]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one,
    pow_succ, inv_pow]
  field_simp [hp0, hp1]

/-- Finite sum over the positive exponents up to the chosen bound. -/
def truncatedPrimeMass (p V : ℕ) : ℝ :=
  ∑ e ∈ Finset.range V, epsTotientWeight (p ^ (e + 1))

/-- The full rational geometric factor. -/
def primeMass (p : ℕ) : ℝ := (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 3

theorem truncatedPrimeMass_nonneg (p V : ℕ) : 0 ≤ truncatedPrimeMass p V := by
  apply Finset.sum_nonneg
  intro e he
  exact epsTotientWeight_nonneg _

theorem truncatedPrimeMass_le {p : ℕ} (hp : p.Prime) (V : ℕ) :
    truncatedPrimeMass p V ≤ primeMass p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := by
    simpa only [one_div] using (div_lt_one hp0).mpr hp1
  have hden : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hr1
  have hm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold truncatedPrimeMass
  simp_rw [epsTotientWeight_prime_pow hp]
  rw [← Finset.mul_sum]
  calc
    _ ≤ (p : ℝ) / ((p : ℝ) - 1) ^ 2 * (1 / (1 - (p : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_left (LambertDigits.Arithmetic.Model.moment_geometric_sum_le hr0 hr1 V)
        (by positivity)
    _ = primeMass p := by
      unfold primeMass
      field_simp [hp0.ne', hm1, hden.ne']

/-- Freely summing the exponents at common prime divisors costs
at most the third power of the local Euler factor. -/
theorem one_add_primeMass_le {p : ℕ} (hp : p.Prime) :
    1 + primeMass p ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hid : ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 - (1 + primeMass p) =
      (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
    unfold primeMass
    field_simp [hp1]
    ring
  have hh : 0 ≤ (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg _)
  rw [← hid] at hh
  linarith

/-- A summable error relative to the main term `1/p`, including at the prime two. -/
theorem primeMass_le_inv_add {p : ℕ} (hp : p.Prime) :
    primeMass p ≤ 1 / (p : ℝ) + 14 * (1 / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hid : 1 / (p : ℝ) + 14 * (1 / (p : ℝ) ^ 2) - primeMass p =
      (((p : ℝ) - 2) * (11 * (p : ℝ) ^ 2 - 17 * (p : ℝ) + 7)) /
        ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 3) := by
    unfold primeMass
    field_simp [hp0.ne', hp1.ne']
    ring
  have hpoly : 0 ≤ 11 * (p : ℝ) ^ 2 - 17 * (p : ℝ) + 7 := by
    nlinarith [sq_nonneg ((p : ℝ) - 1)]
  have hh : 0 ≤ (((p : ℝ) - 2) *
      (11 * (p : ℝ) ^ 2 - 17 * (p : ℝ) + 7)) /
        ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 3) :=
    div_nonneg (mul_nonneg (by linarith) hpoly) (by positivity)
  rw [← hid] at hh
  linarith

/-- The total positive prime-power mass has the same first-order
prime-sum term as the unweighted theory. -/
theorem sum_truncatedPrimeMass_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (V : ℕ → ℕ) :
    (∑ p ∈ P, truncatedPrimeMass p (V p)) ≤
      (∑ p ∈ P, 1 / (p : ℝ)) + 14 := by
  calc
    _ ≤ ∑ p ∈ P, primeMass p :=
      Finset.sum_le_sum (fun p hp => truncatedPrimeMass_le (hP p hp) (V p))
    _ ≤ ∑ p ∈ P, (1 / (p : ℝ) + 14 * (1 / (p : ℝ) ^ 2)) :=
      Finset.sum_le_sum (fun p hp => primeMass_le_inv_add (hP p hp))
    _ = (∑ p ∈ P, 1 / (p : ℝ)) + 14 * ∑ p ∈ P, (1 / (p : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑ p ∈ P, 1 / (p : ℝ)) + 14 := by
      have hh := LambertDigits.Arithmetic.Model.moment_sum_inv_squares_le_one P
        (fun p hp => (hP p hp).two_le)
      linarith

/-- The concrete finite Euler-product side of (4.7): the exponent sums
are actual weights `p^e / φ(p^e)^2`, not free variables.
Only the first reciprocal-prime sum remains as an analytic input. -/
theorem restricted_totient_coefficient_le (P D : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (V : ℕ → ℕ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hprime : (∑ p ∈ P, 1 / (p : ℝ)) + 14 ≤ Q) (j : ℕ) :
    restrictedSupportCoefficient P D (fun p => truncatedPrimeMass p (V p)) j ≤
      (∏ p ∈ P ∩ D, ((p : ℝ) / ((p : ℝ) - 1)) ^ 3) *
        (Q ^ j / (j.factorial : ℝ)) := by
  apply restrictedSupportCoefficient_le
  · intro p hp
    exact truncatedPrimeMass_nonneg p (V p)
  · exact hQ
  · intro p hp
    have hpp := hP p (Finset.mem_inter.mp hp).1
    exact (add_le_add le_rfl (truncatedPrimeMass_le hpp (V p))).trans
      (one_add_primeMass_le hpp)
  · calc
      _ ≤ ∑ p ∈ P, truncatedPrimeMass p (V p) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun p hp hnot => truncatedPrimeMass_nonneg p (V p))
      _ ≤ (∑ p ∈ P, 1 / (p : ℝ)) + 14 := sum_truncatedPrimeMass_le P hP V
      _ ≤ Q := hprime

#print axioms restricted_totient_coefficient_le
#check restricted_totient_coefficient_le

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.CommonPrimeDivisors
-/

/-!
# Common prime divisors cancel exactly from the difference

The smooth factors need not be coprime. The common factor d is removed
first, after which only primes outside its prime-divisor set are counted.
Written proof, (4.5) and (7.1).
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Pairs.EqualValues

def omegaOutside (D : Finset ℕ) (n : ℕ) : ℕ := (n.primeFactors \ D).card

theorem omega_common_mul {d A : ℕ} (hd : d ≠ 0) (hA : A ≠ 0) :
    LambertDigits.Arithmetic.Model.omega (d * A) = LambertDigits.Arithmetic.Model.omega d + omegaOutside d.primeFactors A := by
  rw [omega_primeFactors_card, omega_primeFactors_card, Nat.primeFactors_mul hd hA]
  unfold omegaOutside
  have heq : d.primeFactors ∪ A.primeFactors =
      d.primeFactors ∪ (A.primeFactors \ d.primeFactors) := by
    ext p
    simp only [mem_union, mem_sdiff]
    tauto
  rw [heq]
  apply card_union_of_disjoint
  exact disjoint_left.mpr (fun p hp hq => (mem_sdiff.mp hq).2 hp)

/-- No error of size omega(d): the common factor cancels exactly. -/
theorem omega_common_difference {d A B : ℕ}
    (hd : d ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    (LambertDigits.Arithmetic.Model.omega (d * B) : ℝ) - (LambertDigits.Arithmetic.Model.omega (d * A) : ℝ) =
      (omegaOutside d.primeFactors B : ℝ) - (omegaOutside d.primeFactors A : ℝ) := by
  rw [omega_common_mul hd hB, omega_common_mul hd hA]
  simp only [Nat.cast_add]
  ring

/-- Submultiplicativity of the weight, also with common prime divisors. -/
theorem epsTotientWeight_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    epsTotientWeight (a * b) ≤ epsTotientWeight a * epsTotientWeight b := by
  have hpa : (0 : ℝ) < a.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha)
  have hpb : (0 : ℝ) < b.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb)
  have hphi : (a.totient : ℝ) * (b.totient : ℝ) ≤ (a * b).totient := by
    exact_mod_cast Nat.totient_super_multiplicative a b
  unfold epsTotientWeight
  rw [Nat.cast_mul]
  calc
    (a : ℝ) * (b : ℝ) / ((a * b).totient : ℝ) ^ 2 ≤
        (a : ℝ) * (b : ℝ) / (((a.totient : ℝ) * (b.totient : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b))
        (pow_pos (mul_pos hpa hpb) 2)
        (pow_le_pow_left₀ (mul_pos hpa hpb).le hphi 2)
    _ = _ := by ring

/-- Exact rewriting of the common divisor in the rough-sieve main term. -/
theorem common_factor_weight_identity {d : ℕ} (hd : d ≠ 0) :
    (d : ℝ) * epsTotientWeight d ^ 2 = primeRatio d ^ 4 / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hp0 : (d.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)).ne'
  rw [primeRatio_eq_div_totient hd]
  unfold epsTotientWeight
  field_simp
  <;> ring

#check @LambertDigits.Pairs.EqualValues.omega_common_difference
#check @LambertDigits.Pairs.EqualValues.epsTotientWeight_mul_le
#check @LambertDigits.Pairs.EqualValues.common_factor_weight_identity
#print axioms omega_common_difference
#print axioms epsTotientWeight_mul_le
#print axioms common_factor_weight_identity
end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.BandCounting
-/

/-!
# Actual sources in a fixed roughness band

The orientation variable specifies which smooth kernel exceeds the lower
band boundary. The local omega window remains a concrete property of the
witness pair. Every source point is covered by a finite union of actual
rough-sieve sets; the counting bound uses no local Gaussian assumption.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- All prime divisors lie below the given real bound. -/
def smoothAt (v : ℝ) (a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ v

/-- The band-specific properties of a smooth witness pair.
`c=k` corresponds to the plus case and `c=-k` to the minus case. -/
def bandPairCondition (x y T c : ℝ) (left : Bool) (a b : ℕ) : Prop :=
  (if left then
    x ^ (1 / 3 : ℝ) / y ^ 3 < (a : ℝ) ∧
      smoothAt (y ^ 3) a ∧ smoothAt (x ^ (1 / 3 : ℝ)) b
   else
    x ^ (1 / 3 : ℝ) / y ^ 3 < (b : ℝ) ∧
      smoothAt (y ^ 3) b ∧ smoothAt (x ^ (1 / 3 : ℝ)) a) ∧
  |(LambertDigits.Arithmetic.Model.omega b : ℝ) - LambertDigits.Arithmetic.Model.omega a + c| ≤ T

/-- Actual finite witness pairs, with both kernels at most x^(1/3). -/
def bandPairs (x y T c : ℝ) (left : Bool) : Finset (ℕ × ℕ) :=
  ((Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊) ×ˢ (Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊)).filter
    fun ab => bandPairCondition x y T c left ab.1 ab.2

/-- Only the common divisor that divides the actual gap remains. -/
def compatibleBandPairs (x y T c : ℝ) (k : ℕ) (left : Bool) : Finset (ℕ × ℕ) :=
  (bandPairs x y T c left).filter fun ab => Nat.gcd ab.1 ab.2 ∣ k

/-- Actual collision sources in a band, with existing smooth witnesses. -/
def bandSources (height : ℕ → ℕ) (x y T c : ℝ) (k : ℕ) (left : Bool) : Finset ℕ :=
  (gapSet height x k).filter fun n =>
    ∃ ab ∈ bandPairs x y T c left, n ∈ roughSourceSet x y ab.1 ab.2 k

def bandSourcesPlus (x y T : ℝ) (k : ℕ) (left : Bool) : Finset ℕ :=
  bandSources LambertDigits.Arithmetic.Model.hPlus x y T (k : ℝ) k left

def bandSourcesMinus (x y T : ℝ) (k : ℕ) (left : Bool) : Finset ℕ :=
  bandSources LambertDigits.Arithmetic.Model.hMinus x y T (-(k : ℝ)) k left

/-- Every witness is positive and satisfies both actual kernel bounds. -/
theorem bandPairs_bounds {x y T c : ℝ} {left : Bool} {ab : ℕ × ℕ}
    (hab : ab ∈ bandPairs x y T c left) :
    0 < ab.1 ∧ 0 < ab.2 ∧
      (ab.1 : ℝ) ≤ x ^ (1 / 3 : ℝ) ∧ (ab.2 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
  have hp := mem_product.mp (mem_filter.mp hab).1
  have ha := mem_Icc.mp hp.1
  have hb := mem_Icc.mp hp.2
  have ha0 : 0 < ab.1 := by omega
  have hb0 : 0 < ab.2 := by omega
  exact ⟨ha0, hb0, (Nat.le_floor_iff' ha0.ne').mp ha.2,
    (Nat.le_floor_iff' hb0.ne').mp hb.2⟩

/-- At every existing source, the common kernel divisor divides the gap. -/
theorem source_gcd_dvd_gap {a b n k : ℕ}
    (ha : a ∣ n) (hb : b ∣ n + k) : Nat.gcd a b ∣ k := by
  have hn : Nat.gcd a b ∣ n := (Nat.gcd_dvd_left a b).trans ha
  have hnk : Nat.gcd a b ∣ n + k := (Nat.gcd_dvd_right a b).trans hb
  have hnZ : (Nat.gcd a b : ℤ) ∣ (n : ℤ) := by exact_mod_cast hn
  have hnkZ : (Nat.gcd a b : ℤ) ∣ ((n + k : ℕ) : ℤ) := by exact_mod_cast hnk
  have hkZ : (Nat.gcd a b : ℤ) ∣ (k : ℤ) := by
    simpa only [Nat.cast_add, add_sub_cancel_left] using dvd_sub hnkZ hnZ
  exact_mod_cast hkZ

/-- Concrete coverage of the sources by the corresponding rough-sieve sets. -/
theorem bandSources_subset_rough_union (height : ℕ → ℕ)
    (x y T c : ℝ) (k : ℕ) (left : Bool) :
    bandSources height x y T c k left ⊆
      (compatibleBandPairs x y T c k left).biUnion
        (fun ab => roughSourceSet x y ab.1 ab.2 k) := by
  intro n hn
  obtain ⟨_hgap, ab, hab, hrough⟩ := mem_filter.mp hn
  have hdiv := (mem_filter.mp hrough).2
  exact mem_biUnion.mpr ⟨ab,
    mem_filter.mpr ⟨hab, source_gcd_dvd_gap hdiv.1 hdiv.2.1⟩, hrough⟩

/-- The actual passage from cardinality to a double sum for a fixed band. -/
theorem bandSources_card_le_rough_sum (height : ℕ → ℕ)
    (x y T c : ℝ) (k : ℕ) (left : Bool) :
    (bandSources height x y T c k left).card ≤
      ∑ ab ∈ compatibleBandPairs x y T c k left,
        (roughSourceSet x y ab.1 ab.2 k).card := by
  exact (card_le_card (bandSources_subset_rough_union height x y T c k left)).trans
    Finset.card_biUnion_le

/-- The local rough-sieve majorant is exactly the weighted double summand. -/
theorem rough_majorant_weight_identity (x y C : ℝ) {a b k : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    C * (x * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ))) *
        primeRatio a ^ 2 * primeRatio b ^ 2 * primeRatio k ^ 2 / (Real.log y) ^ 2 =
      (C * x * primeRatio k ^ 2 / (Real.log y) ^ 2) *
        ((Nat.gcd a b : ℝ) * epsTotientWeight a * epsTotientWeight b) := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hpa : (a.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha)).ne'
  have hpb : (b.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb)).ne'
  rw [primeRatio_eq_div_totient ha, primeRatio_eq_div_totient hb]
  unfold epsTotientWeight
  field_simp [haR, hbR, hpa, hpb]
  <;> ring

/-- The complete weighted counting step, uniform in every fixed band.
The smoothness properties and local omega window remain part of the
finite summation set. -/
theorem bandSources_weighted_bound (height : ℕ → ℕ)
    (x y T c : ℝ) (k : ℕ) (left : Bool)
    (hx : roughSieveThreshold ≤ x) (hy : 2 ≤ y)
    (hyX : y ≤ x ^ (1 / 3 : ℝ)) (hk : 0 < k) :
    ((bandSources height x y T c k left).card : ℝ) ≤
      (roughSieveConstant * x * primeRatio k ^ 2 / (Real.log y) ^ 2) *
        ∑ ab ∈ compatibleBandPairs x y T c k left,
          (Nat.gcd ab.1 ab.2 : ℝ) * epsTotientWeight ab.1 * epsTotientWeight ab.2 := by
  have hn := bandSources_card_le_rough_sum height x y T c k left
  have hcast : ((bandSources height x y T c k left).card : ℝ) ≤
      ∑ ab ∈ compatibleBandPairs x y T c k left,
        ((roughSourceSet x y ab.1 ab.2 k).card : ℝ) := by
    have hh : ((bandSources height x y T c k left).card : ℝ) ≤
        ((∑ ab ∈ compatibleBandPairs x y T c k left,
          (roughSourceSet x y ab.1 ab.2 k).card : ℕ) : ℝ) := Nat.cast_le.mpr hn
    simpa only [Nat.cast_sum] using hh
  calc
    _ ≤ ∑ ab ∈ compatibleBandPairs x y T c k left,
        ((roughSourceSet x y ab.1 ab.2 k).card : ℝ) := hcast
    _ ≤ ∑ ab ∈ compatibleBandPairs x y T c k left,
        (roughSieveConstant * x * primeRatio k ^ 2 / (Real.log y) ^ 2) *
          ((Nat.gcd ab.1 ab.2 : ℝ) * epsTotientWeight ab.1 * epsTotientWeight ab.2) := by
      apply sum_le_sum
      intro ab hab
      obtain ⟨ha, hb, haX, hbX⟩ := bandPairs_bounds (mem_filter.mp hab).1
      have hh := roughSourceSet_logarithmic x y ab.1 ab.2 k hx hy hyX ha hb hk haX hbX
      rw [rough_majorant_weight_identity x y roughSieveConstant ha.ne' hb.ne'] at hh
      exact hh
    _ = _ := (mul_sum _ _ _).symm

/-- The common divisor and the two reduced factors are canonical. -/
def bandReduction (ab : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  (Nat.gcd ab.1 ab.2, ab.1 / Nat.gcd ab.1 ab.2, ab.2 / Nat.gcd ab.1 ab.2)

/-- Exact reconstruction, even without a positivity hypothesis. -/
theorem bandReduction_reconstruct (ab : ℕ × ℕ) :
    (bandReduction ab).1 * (bandReduction ab).2.1 = ab.1 ∧
    (bandReduction ab).1 * (bandReduction ab).2.2 = ab.2 := by
  exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left ab.1 ab.2),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ab.1 ab.2)⟩

theorem bandReduction_injective : Function.Injective bandReduction := by
  intro ab cd heq
  have ha := (bandReduction_reconstruct ab).1
  have hb := (bandReduction_reconstruct ab).2
  rw [heq] at ha hb
  exact Prod.ext (ha.symm.trans (bandReduction_reconstruct cd).1)
    (hb.symm.trans (bandReduction_reconstruct cd).2)

/-- The canonically reindexed finite band set; every condition is retained. -/
def reducedBandWitnesses (x y T c : ℝ) (k : ℕ) (left : Bool) : Finset (ℕ × (ℕ × ℕ)) :=
  (compatibleBandPairs x y T c k left).image bandReduction

/-- General exact reindexing a=dA,b=dB for every double summand. -/
theorem sum_compatibleBandPairs_eq_reduced (x y T c : ℝ) (k : ℕ) (left : Bool)
    (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ ab ∈ compatibleBandPairs x y T c k left, F (Nat.gcd ab.1 ab.2) ab.1 ab.2) =
      ∑ dAB ∈ reducedBandWitnesses x y T c k left,
        F dAB.1 (dAB.1 * dAB.2.1) (dAB.1 * dAB.2.2) := by
  unfold reducedBandWitnesses
  rw [sum_image bandReduction_injective.injOn]
  apply sum_congr rfl
  intro ab hab
  rw [(bandReduction_reconstruct ab).1, (bandReduction_reconstruct ab).2]
  rfl

/-- Every reduced witness satisfies d|k and reconstructs an admissible band pair. -/
theorem reducedBandWitnesses_properties {x y T c : ℝ} {k : ℕ} {left : Bool}
    {dAB : ℕ × (ℕ × ℕ)} (hdAB : dAB ∈ reducedBandWitnesses x y T c k left) :
    0 < dAB.1 ∧ 0 < dAB.2.1 ∧ 0 < dAB.2.2 ∧ dAB.1 ∣ k ∧
      (dAB.1 * dAB.2.1, dAB.1 * dAB.2.2) ∈ bandPairs x y T c left := by
  obtain ⟨ab, hab, rfl⟩ := mem_image.mp hdAB
  have hab0 := (mem_filter.mp hab).1
  have hdiv := (mem_filter.mp hab).2
  obtain ⟨ha, hb, _haX, _hbX⟩ := bandPairs_bounds hab0
  have hd : 0 < (bandReduction ab).1 := Nat.gcd_pos_of_pos_left ab.2 ha
  have hA : 0 < (bandReduction ab).2.1 := by
    apply Nat.pos_of_ne_zero
    intro hz
    have he := (bandReduction_reconstruct ab).1
    rw [hz, mul_zero] at he
    exact ha.ne' he.symm
  have hB : 0 < (bandReduction ab).2.2 := by
    apply Nat.pos_of_ne_zero
    intro hz
    have he := (bandReduction_reconstruct ab).2
    rw [hz, mul_zero] at he
    exact hb.ne' he.symm
  refine ⟨hd, hA, hB, hdiv, ?_⟩
  rw [(bandReduction_reconstruct ab).1, (bandReduction_reconstruct ab).2]
  exact hab0

/-- In the local window, the common prime divisors are removed exactly. -/
theorem reducedBandWitnesses_omega_window {x y T c : ℝ} {k : ℕ} {left : Bool}
    {dAB : ℕ × (ℕ × ℕ)} (hdAB : dAB ∈ reducedBandWitnesses x y T c k left) :
    |(omegaOutside dAB.1.primeFactors dAB.2.2 : ℝ) -
      omegaOutside dAB.1.primeFactors dAB.2.1 + c| ≤ T := by
  obtain ⟨hd, hA, hB, _hdk, hpair⟩ := reducedBandWitnesses_properties hdAB
  have hwindow := (mem_filter.mp hpair).2.2
  have he := omega_common_difference hd.ne' hA.ne' hB.ne'
  rwa [he] at hwindow

/-- The common divisor costs only r(d)^4/d in the weighted summand. -/
theorem reduced_pair_weight_le {d A B : ℕ}
    (hd : d ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    (d : ℝ) * epsTotientWeight (d * A) * epsTotientWeight (d * B) ≤
      (primeRatio d ^ 4 / (d : ℝ)) * epsTotientWeight A * epsTotientWeight B := by
  have hleft := epsTotientWeight_mul_le hd hA
  have hright := epsTotientWeight_mul_le hd hB
  calc
    _ ≤ (d : ℝ) * (epsTotientWeight d * epsTotientWeight A) *
        (epsTotientWeight d * epsTotientWeight B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hleft (Nat.cast_nonneg d)) hright
        (epsTotientWeight_nonneg _)
        (mul_nonneg (Nat.cast_nonneg d)
          (mul_nonneg (epsTotientWeight_nonneg d) (epsTotientWeight_nonneg A)))
    _ = ((d : ℝ) * epsTotientWeight d ^ 2) *
        epsTotientWeight A * epsTotientWeight B := by ring
    _ = _ := by rw [common_factor_weight_identity hd]

/-- The weighted double summand after reindexing by the common divisor. -/
theorem band_weight_sum_le_reduced (x y T c : ℝ) (k : ℕ) (left : Bool) :
    (∑ ab ∈ compatibleBandPairs x y T c k left,
      (Nat.gcd ab.1 ab.2 : ℝ) * epsTotientWeight ab.1 * epsTotientWeight ab.2) ≤
      ∑ dAB ∈ reducedBandWitnesses x y T c k left,
        (primeRatio dAB.1 ^ 4 / (dAB.1 : ℝ)) *
          epsTotientWeight dAB.2.1 * epsTotientWeight dAB.2.2 := by
  rw [sum_compatibleBandPairs_eq_reduced x y T c k left
    (fun d a b => (d : ℝ) * epsTotientWeight a * epsTotientWeight b)]
  apply sum_le_sum
  intro dAB hdAB
  obtain ⟨hd, hA, hB, _hdk, _hpair⟩ := reducedBandWitnesses_properties hdAB
  exact reduced_pair_weight_le hd.ne' hA.ne' hB.ne'

#check @LambertDigits.Pairs.EqualValues.bandSources_weighted_bound
#check @LambertDigits.Pairs.EqualValues.band_weight_sum_le_reduced
#check @LambertDigits.Pairs.EqualValues.reducedBandWitnesses_omega_window
#print axioms bandSources_weighted_bound
#print axioms band_weight_sum_le_reduced
#print axioms reducedBandWitnesses_omega_window

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.NatFiber
-/

/-!
# Natural numbers as finite prime-exponent fibers

A positive integer is uniquely determined by its prime factorization.
The divisors of a fixed positive integer form exactly a finite box
of prime exponents. Both statements are connected here with the actual
weight `n / φ(n)^2` and the number of prime divisors outside `D`.

The subsequent evaluation of such a filtered exponent box as a
`restrictedSupportCoefficient` is neither assumed nor claimed to have
already been established in this module.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- The concrete sieve weight as an arithmetic function. -/
def epsTotientAF : ArithmeticFunction ℝ :=
  ⟨epsTotientWeight, by simp [epsTotientWeight]⟩

theorem epsTotientAF_isMultiplicative : epsTotientAF.IsMultiplicative := by
  constructor
  · simp [epsTotientAF, epsTotientWeight]
  · intro m n hcop
    change epsTotientWeight (m * n) = epsTotientWeight m * epsTotientWeight n
    unfold epsTotientWeight
    rw [Nat.totient_mul hcop]
    simp only [Nat.cast_mul, mul_pow, div_mul_div_comm]

theorem epsTotientWeight_factorization {n : ℕ} (hn : n ≠ 0) :
    epsTotientWeight n =
      n.factorization.prod (fun p e => epsTotientWeight (p ^ e)) := by
  exact epsTotientAF_isMultiplicative.multiplicative_factorization epsTotientAF hn

/-- Divisors with allowed prime divisors and exactly `j` prime divisors outside `D`. -/
def divisorOmegaFiber (M : ℕ) (P D : Finset ℕ) (j : ℕ) : Finset ℕ :=
  M.divisors.filter (fun n => n.primeFactors ⊆ P ∧ (n.primeFactors \ D).card = j)

/-- The same fiber as a finite box of prime exponents. -/
def boundedExponentFiber (M : ℕ) (P D : Finset ℕ) (j : ℕ) : Finset (ℕ →₀ ℕ) :=
  (Finset.Iic M.factorization).filter
    (fun e => e.support ⊆ P ∧ (e.support \ D).card = j)

/-- Exact finite reindexing; in particular, no error is introduced
by multiple exponent profiles representing the same natural number. -/
theorem divisorFiber_eq_exponentFiber (M : ℕ) (hM : M ≠ 0)
    (P D : Finset ℕ) (j : ℕ) :
    (∑ n ∈ divisorOmegaFiber M P D j, epsTotientWeight n) =
      ∑ e ∈ boundedExponentFiber M P D j,
        e.prod (fun p v => epsTotientWeight (p ^ v)) := by
  unfold divisorOmegaFiber boundedExponentFiber
  refine Finset.sum_bij'
    (fun n _ => n.factorization)
    (fun e _ => e.prod (fun p v => p ^ v)) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnM, hnP, hnJ⟩ := Finset.mem_filter.mp hn
    have hdiv := Nat.dvd_of_mem_divisors hnM
    have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero hM hdiv
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_Iic.mpr ((Nat.factorization_le_iff_dvd hn0 hM).mpr hdiv)
    · simpa only [Nat.support_factorization] using And.intro hnP hnJ
  · intro e he
    obtain ⟨heM, heP, heJ⟩ := Finset.mem_filter.mp he
    have hele : e ≤ M.factorization := Finset.mem_Iic.mp heM
    have hdiv := Nat.prod_pow_dvd_of_le_factorization hele
    have hfac := Nat.factorization_prod_pow_eq_self_of_le_factorization hele
    apply Finset.mem_filter.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨hdiv, hM⟩
    · have hs : (e.prod (fun p v => p ^ v)).primeFactors = e.support := by
        rw [← Nat.support_factorization, hfac]
      simpa only [hs] using And.intro heP heJ
  · intro n hn
    have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn).1
    exact Nat.prod_factorization_pow_eq_self (ne_zero_of_dvd_ne_zero hM hdiv)
  · intro e he
    exact Nat.factorization_prod_pow_eq_self_of_le_factorization
      (Finset.mem_Iic.mp (Finset.mem_filter.mp he).1)
  · intro n hn
    have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn).1
    exact epsTotientWeight_factorization (ne_zero_of_dvd_ne_zero hM hdiv)

/-- The actual fiber of positive integers up to `N`. -/
def smoothOmegaFiber (N : ℕ) (P D : Finset ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter
    (fun n => n.primeFactors ⊆ P ∧ (n.primeFactors \ D).card = j)

/-- Any common multiple provides a finite upper box. -/
theorem smoothOmegaFiber_le_divisorFiber (N M : ℕ) (hM : M ≠ 0)
    (P D : Finset ℕ) (j : ℕ)
    (hdiv : ∀ n ∈ Finset.Icc 1 N, n ∣ M) :
    (∑ n ∈ smoothOmegaFiber N P D j, epsTotientWeight n) ≤
      ∑ n ∈ divisorOmegaFiber M P D j, epsTotientWeight n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hnN, hnP⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdiv n hnN, hM⟩, hnP⟩
  · intro n hn hnot
    exact epsTotientWeight_nonneg n

/-- Every positive integer up to `N` divides `N!`; this permits reduction
to a finite prime-exponent box without an additional arithmetic assumption. -/
theorem smoothOmegaFiber_le_exponentFiber (N : ℕ) (P D : Finset ℕ) (j : ℕ) :
    (∑ n ∈ smoothOmegaFiber N P D j, epsTotientWeight n) ≤
      ∑ e ∈ boundedExponentFiber N.factorial P D j,
        e.prod (fun p v => epsTotientWeight (p ^ v)) := by
  rw [← divisorFiber_eq_exponentFiber N.factorial (Nat.factorial_ne_zero N) P D j]
  apply smoothOmegaFiber_le_divisorFiber N N.factorial (Nat.factorial_ne_zero N) P D j
  intro n hn
  have hh := Finset.mem_Icc.mp hn
  exact Nat.dvd_factorial (Nat.lt_of_lt_of_le Nat.zero_lt_one hh.1) hh.2

#print axioms smoothOmegaFiber_le_exponentFiber
#check smoothOmegaFiber_le_exponentFiber

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.ExponentCoefficients
-/

/-!
# Evaluation of finite prime-exponent fibers

A fixed support set requires positive exponents exactly on that set.
The sum of their product weights is therefore the product of the finite
positive-exponent sums. Together with the natural-number fiber module and the weighted
coefficient theorem, this gives the natural-number fiber in (4.7).
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- Finite exponent profiles that are positive exactly on `s`. -/
def positiveExponentBox (s : Finset ℕ) (V : ℕ → ℕ) : Finset (ℕ →₀ ℕ) :=
  s.finsupp (fun p => Finset.Icc 1 (V p))

theorem mem_positiveExponentBox {s : Finset ℕ} {V : ℕ → ℕ} {e : ℕ →₀ ℕ} :
    e ∈ positiveExponentBox s V ↔
      e.support = s ∧ ∀ p ∈ s, e p ≤ V p := by
  unfold positiveExponentBox
  rw [Finset.mem_finsupp_iff]
  constructor
  · rintro ⟨hes, heV⟩
    have hse : s ⊆ e.support := by
      intro p hp
      apply Finsupp.mem_support_iff.mpr
      have hh := (Finset.mem_Icc.mp (heV p hp)).1
      omega
    exact ⟨Finset.Subset.antisymm hes hse,
      fun p hp => (Finset.mem_Icc.mp (heV p hp)).2⟩
  · rintro ⟨hes, heV⟩
    refine ⟨Finset.subset_of_eq hes, ?_⟩
    intro p hp
    have hpe : p ∈ e.support := by rw [hes]; exact hp
    have hp0 : 0 < e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpe)
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hp0, heV p hp⟩

/-- The finite product-sum identity on a fixed support set. -/
theorem sum_positiveExponentBox (s : Finset ℕ) (V : ℕ → ℕ)
    (W : ℕ → ℕ → ℝ) (hW0 : ∀ p, W p 0 = 1) :
    (∑ e ∈ positiveExponentBox s V, e.prod W) =
      ∏ p ∈ s, ∑ v ∈ Finset.Icc 1 (V p), W p v := by
  letI : DecidableEq ℕ := Classical.decEq ℕ
  unfold positiveExponentBox Finset.finsupp
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  simp_rw [Finsupp.prod_indicator_index_eq_prod_attach _ (fun p _ => hW0 p)]
  exact (Finset.prod_sum s (fun p => Finset.Icc 1 (V p)) W).symm

/-- Complete finite evaluation of an exponent box filtered by support size.
No statement about natural numbers is assumed. -/
theorem sum_bounded_profiles_eq_coefficient
    (f : ℕ →₀ ℕ) (P D : Finset ℕ) (j : ℕ)
    (W : ℕ → ℕ → ℝ) (hW0 : ∀ p, W p 0 = 1) :
    (∑ e ∈ (Finset.Iic f).filter
        (fun e => e.support ⊆ P ∧ (e.support \ D).card = j), e.prod W) =
      restrictedSupportCoefficient P D
        (fun p => ∑ v ∈ Finset.Icc 1 (f p), W p v) j := by
  let S : Finset (ℕ →₀ ℕ) := (Finset.Iic f).filter
    (fun e => e.support ⊆ P ∧ (e.support \ D).card = j)
  let T : Finset (Finset ℕ) := P.powerset.filter (fun s => (s \ D).card = j)
  have hmap : ∀ e ∈ S, e.support ∈ T := by
    intro e he
    obtain ⟨heI, heP, heJ⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr heP, heJ⟩
  have hbox : ∀ s ∈ T,
      S.filter (fun e => e.support = s) = positiveExponentBox s f := by
    intro s hs
    obtain ⟨hsP, hsJ⟩ := Finset.mem_filter.mp hs
    have hsP' : s ⊆ P := Finset.mem_powerset.mp hsP
    ext e
    constructor
    · intro he
      obtain ⟨heS, hes⟩ := Finset.mem_filter.mp he
      have hele : e ≤ f := Finset.mem_Iic.mp (Finset.mem_filter.mp heS).1
      exact mem_positiveExponentBox.mpr ⟨hes, fun p hp => hele p⟩
    · intro he
      obtain ⟨hes, heV⟩ := mem_positiveExponentBox.mp he
      apply Finset.mem_filter.mpr
      refine ⟨?_, hes⟩
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_Iic.mpr
        intro p
        by_cases hp : p ∈ s
        · exact heV p hp
        · have hp0 : e p = 0 := Finsupp.notMem_support_iff.mp (by simpa [hes] using hp)
          rw [hp0]
          exact Nat.zero_le _
      · simpa only [hes] using And.intro hsP' hsJ
  calc
    _ = ∑ s ∈ T, ∑ e ∈ S.filter (fun e => e.support = s), e.prod W :=
      (Finset.sum_fiberwise_of_maps_to hmap (fun e => e.prod W)).symm
    _ = ∑ s ∈ T, ∏ p ∈ s, ∑ v ∈ Finset.Icc 1 (f p), W p v := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hbox s hs, sum_positiveExponentBox s f W hW0]
    _ = _ := rfl

theorem sum_Icc_totientWeight_eq_truncated (p V : ℕ) :
    (∑ v ∈ Finset.Icc 1 V, epsTotientWeight (p ^ v)) = truncatedPrimeMass p V := by
  have hset : Finset.Icc 1 V = Finset.Ico 1 (V + 1) := by
    ext v
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm, truncatedPrimeMass]

/-- The exponent box is exactly the finite Euler coefficient already
bounded, with the concrete geometric prime-power masses. -/
theorem exponentFiber_eq_restrictedCoefficient
    (M : ℕ) (P D : Finset ℕ) (j : ℕ) :
    (∑ e ∈ boundedExponentFiber M P D j,
      e.prod (fun p v => epsTotientWeight (p ^ v))) =
      restrictedSupportCoefficient P D
        (fun p => truncatedPrimeMass p (M.factorization p)) j := by
  unfold boundedExponentFiber
  rw [sum_bounded_profiles_eq_coefficient M.factorization P D j
    (fun p v => epsTotientWeight (p ^ v)) (fun p => by simp [epsTotientWeight])]
  simp_rw [sum_Icc_totientWeight_eq_truncated]

/-- The finite natural-number fiber step (4.7), under a single precise
Mertens input for the first reciprocal-prime sum. -/
theorem smoothOmegaFiber_totient_bound (N : ℕ) (P D : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (Q : ℝ) (hQ : 0 ≤ Q)
    (hprime : (∑ p ∈ P, 1 / (p : ℝ)) + 14 ≤ Q) (j : ℕ) :
    (∑ n ∈ smoothOmegaFiber N P D j, epsTotientWeight n) ≤
      (∏ p ∈ P ∩ D, ((p : ℝ) / ((p : ℝ) - 1)) ^ 3) *
        (Q ^ j / (j.factorial : ℝ)) := by
  have hh := smoothOmegaFiber_le_exponentFiber N P D j
  rw [exponentFiber_eq_restrictedCoefficient] at hh
  exact hh.trans (restricted_totient_coefficient_le P D hP
    N.factorial.factorization Q hQ hprime j)

#print axioms smoothOmegaFiber_totient_bound
#check smoothOmegaFiber_totient_bound

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.TiltWeights
-/

/-!
# Local weights after the size tilt

The size factor `n^σ` replaces the geometric prime-power mass by a
rational factor with `τ = p^σ`. The elementary local bounds are first
established for real `p, τ`. The summable error is `50/p²`, within the
constant 54 reserved in the written proof.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- The rational positive-exponent factor after a prime tilt `τ`. -/
def tiltLocalMass (p τ : ℝ) : ℝ :=
  (τ / p) * (p / (p - 1)) ^ 2 / (1 - τ / p)

theorem primeRatio_sq_bounds {p : ℝ} (hp : 2 ≤ p) :
    0 ≤ (p / (p - 1)) ^ 2 - 1 ∧
      (p / (p - 1)) ^ 2 - 1 ≤ 8 / p ∧ (p / (p - 1)) ^ 2 ≤ 4 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hid : (p / (p - 1)) ^ 2 - 1 = (2 * p - 1) / (p - 1) ^ 2 := by
    field_simp [hp1.ne'] <;> ring
  have hlo : 0 ≤ (p / (p - 1)) ^ 2 - 1 := by
    rw [hid]
    exact div_nonneg (by linarith) (sq_nonneg _)
  have herr : (p / (p - 1)) ^ 2 - 1 ≤ 8 / p := by
    rw [hid]
    apply (div_le_div_iff₀ (sq_pos_of_pos hp1) hp0).mpr
    nlinarith [sq_nonneg (p - 2)]
  have hr2 : p / (p - 1) ≤ 2 := (div_le_iff₀ hp1).mpr (by linarith)
  have hhi : (p / (p - 1)) ^ 2 ≤ 4 := by
    have hh := pow_le_pow_left₀ (div_nonneg hp0.le hp1.le) hr2 2
    norm_num at hh ⊢
    exact hh
  exact ⟨hlo, herr, hhi⟩

/-- Uniform rational local bounds including the main term. -/
theorem tiltLocalMass_bounds {p τ : ℝ} (hp : 2 ≤ p)
    (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2) (hq : τ / p ≤ 3 / 5) :
    0 ≤ tiltLocalMass p τ ∧ tiltLocalMass p τ ≤ 24 / p ∧
      tiltLocalMass p τ ≤ τ / p + 50 / p ^ 2 := by
  let q : ℝ := τ / p
  let A : ℝ := (p / (p - 1)) ^ 2
  let B : ℝ := 1 / (1 - q)
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 ≤ q := div_nonneg hτ0 hp0.le
  have hq2 : q ≤ 2 / p := div_le_div_of_nonneg_right hτ2 hp0.le
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hd : 0 < 1 - q := sub_pos.mpr hq1
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB : B ≤ 5 / 2 := by
    apply (div_le_iff₀ hd).mpr
    dsimp [q] at hd ⊢
    linarith
  have hAb := primeRatio_sq_bounds hp
  have hA0 : 0 ≤ A := sq_nonneg _
  have hA4 : A ≤ 4 := hAb.2.2
  have hAm0 : 0 ≤ A - 1 := hAb.1
  have hAm8 : A - 1 ≤ 8 / p := hAb.2.1
  have heq : tiltLocalMass p τ = q * A * B := by
    dsimp [tiltLocalMass, q, A, B]
    ring
  have hnonneg : 0 ≤ tiltLocalMass p τ := by rw [heq]; positivity
  have hfirst : tiltLocalMass p τ ≤ 24 / p := by
    calc
      _ = q * A * B := heq
      _ ≤ (2 / p) * 4 * (5 / 2) :=
        mul_le_mul (mul_le_mul hq2 hA4 hA0 (by positivity)) hB hB0 (by positivity)
      _ = 20 / p := by ring
      _ ≤ 24 / p := div_le_div_of_nonneg_right (by norm_num) hp0.le
  have hsplit : tiltLocalMass p τ = q + q * (A - 1) * B + q ^ 2 * B := by
    rw [heq]
    dsimp [B]
    field_simp [hd.ne'] <;> ring
  have hterm₁ : q * (A - 1) * B ≤ (2 / p) * (8 / p) * (5 / 2) :=
    mul_le_mul (mul_le_mul hq2 hAm8 hAm0 (by positivity)) hB hB0 (by positivity)
  have hterm₂ : q ^ 2 * B ≤ (2 / p) ^ 2 * (5 / 2) :=
    mul_le_mul (pow_le_pow_left₀ hq0 hq2 2) hB hB0 (by positivity)
  have herr : tiltLocalMass p τ ≤ τ / p + 50 / p ^ 2 := by
    calc
      _ = q + q * (A - 1) * B + q ^ 2 * B := hsplit
      _ ≤ q + (2 / p) * (8 / p) * (5 / 2) + (2 / p) ^ 2 * (5 / 2) :=
        add_le_add (add_le_add le_rfl hterm₁) hterm₂
      _ = τ / p + 50 / p ^ 2 := by
        dsimp [q]
        field_simp [hp0.ne'] <;> ring
  exact ⟨hnonneg, hfirst, herr⟩

/-- Freely summing the exponents at common prime divisors costs
at most the fixed power 24 of the local Euler factor. -/
theorem one_add_tiltLocalMass_le {p τ : ℝ} (hp : 2 ≤ p)
    (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2) (hq : τ / p ≤ 3 / 5) :
    1 + tiltLocalMass p τ ≤ (p / (p - 1)) ^ 24 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hi : 1 / p ≤ 1 / (p - 1) :=
    one_div_le_one_div_of_le hp1 (by linarith)
  have hber := pow_add_mul_le_add_pow (a := (1 : ℝ)) (b := 1 / (p - 1))
    (by norm_num) (by positivity) 24
  norm_num only [one_pow, Nat.cast_ofNat, mul_one] at hber
  have heq : 1 + 1 / (p - 1) = p / (p - 1) := by
    field_simp [hp1.ne'] <;> ring
  calc
    _ ≤ 1 + 24 / p := add_le_add le_rfl (tiltLocalMass_bounds hp hτ0 hτ2 hq).2.1
    _ = 1 + 24 * (1 / p) := by ring
    _ ≤ 1 + 24 * (1 / (p - 1)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by norm_num))
    _ ≤ (1 + 1 / (p - 1)) ^ 24 := hber
    _ = _ := by rw [heq]

theorem exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have ht1 : t < 1 := by linarith
  apply (Real.exp_bound_div_one_sub_of_interval ht0 ht1).trans
  apply (div_le_iff₀ (sub_pos.mpr ht1)).mpr
  nlinarith [mul_nonneg ht0 (show 0 ≤ 1 - 2 * t by linarith)]

/-- The upper bound `σ ≤ 1/4` keeps even the prime two
uniformly away from the pole of the geometric series. -/
theorem rpow_div_le_three_fifths {p σ : ℝ} (hp : 2 ≤ p) (hσ : σ ≤ 1 / 4) :
    p ^ σ / p ≤ 3 / 5 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hτ4 : (p ^ σ) ^ (4 : ℕ) ≤ p := by
    rw [← Real.rpow_mul_natCast hp0.le σ 4]
    simpa only [Nat.cast_ofNat, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hp1 (show σ * (4 : ℝ) ≤ 1 by linarith)
  have hq4 : (p ^ σ / p) ^ (4 : ℕ) ≤ 1 / p ^ (3 : ℕ) := by
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos hp0 4) (pow_pos hp0 3)).mpr
    calc
      _ ≤ p * p ^ (3 : ℕ) := mul_le_mul_of_nonneg_right hτ4 (by positivity)
      _ = _ := by ring
  have hp3 : (8 : ℝ) ≤ p ^ (3 : ℕ) := by
    have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hp 3
    norm_num at hh
    exact hh
  have hq4' : (p ^ σ / p) ^ (4 : ℕ) ≤ (3 / 5 : ℝ) ^ (4 : ℕ) := by
    apply hq4.trans
    apply (one_div_le_one_div_of_le (show (0 : ℝ) < 8 by norm_num) hp3).trans
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) hq4'

/-- The tilt changes the first prime mass only by the expected
logarithmic term and an absolutely summable remainder. -/
theorem tilted_prime_mass_bound {p σ : ℝ} (hp : 2 ≤ p)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 4) (hlog : Real.log p * σ ≤ 1 / 2) :
    0 ≤ tiltLocalMass p (p ^ σ) ∧
      1 + tiltLocalMass p (p ^ σ) ≤ (p / (p - 1)) ^ 24 ∧
      tiltLocalMass p (p ^ σ) ≤
        1 / p + 2 * σ * (Real.log p / p) + 50 * (1 / p ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hτ0 : 0 ≤ p ^ σ := Real.rpow_nonneg hp0.le σ
  have hlog0 : 0 ≤ Real.log p * σ :=
    mul_nonneg (Real.log_nonneg (by linarith)) hσ0
  have hτ : p ^ σ ≤ 1 + 2 * (Real.log p * σ) := by
    rw [Real.rpow_def_of_pos hp0]
    exact exp_le_one_add_two_mul hlog0 hlog
  have hτ2 : p ^ σ ≤ 2 := by linarith
  have hq := rpow_div_le_three_fifths hp hσ
  have hb := tiltLocalMass_bounds hp hτ0 hτ2 hq
  refine ⟨hb.1, one_add_tiltLocalMass_le hp hτ0 hτ2 hq, ?_⟩
  calc
    _ ≤ p ^ σ / p + 50 / p ^ 2 := hb.2.2
    _ ≤ (1 + 2 * (Real.log p * σ)) / p + 50 / p ^ 2 :=
      add_le_add (div_le_div_of_nonneg_right hτ hp0.le) le_rfl
    _ = _ := by ring

/-- Finite Mertens connection for the tilt error. The two remaining
sums are exactly the first and second Mertens main terms. -/
theorem sum_tilted_prime_mass_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 4)
    (hlog : ∀ p ∈ P, Real.log (p : ℝ) * σ ≤ 1 / 2) :
    (∑ p ∈ P, tiltLocalMass (p : ℝ) ((p : ℝ) ^ σ)) ≤
      (∑ p ∈ P, 1 / (p : ℝ)) +
        2 * σ * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) + 50 := by
  have hs : (∑ p ∈ P, tiltLocalMass (p : ℝ) ((p : ℝ) ^ σ)) ≤
      ∑ p ∈ P, (1 / (p : ℝ) + 2 * σ * (Real.log (p : ℝ) / (p : ℝ)) +
        50 * (1 / (p : ℝ) ^ 2)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    exact (tilted_prime_mass_bound hp2 hσ0 hσ (hlog p hp)).2.2
  have hsq := LambertDigits.Arithmetic.Model.moment_sum_inv_squares_le_one P (fun p hp => (hP p hp).two_le)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  linarith

#print axioms sum_tilted_prime_mass_le
#check sum_tilted_prime_mass_le

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.TiltFiber
-/

/-!
# The actual natural-number fiber after the size tilt

This module connects the finite coefficient calculation with the concrete
weight `n^σ * n/φ(n)^2`. The general intermediate step holds for every
nonnegative multiplicative arithmetic function and requires only local
prime-power masses.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

private theorem sum_Icc_one_eq_sum_range_succ (f : ℕ → ℝ) (V : ℕ) :
    (∑ v ∈ Finset.Icc 1 V, f v) = ∑ v ∈ Finset.range V, f (v + 1) := by
  have hset : Finset.Icc 1 V = Finset.Ico 1 (V + 1) := by
    ext v
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm]

/-- Reindexing for an arbitrary multiplicative weight. -/
theorem divisorFiber_profile_eq (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (M : ℕ) (hM : M ≠ 0) (P D : Finset ℕ) (j : ℕ) :
    (∑ n ∈ divisorOmegaFiber M P D j, f n) =
      restrictedSupportCoefficient P D
        (fun p => ∑ v ∈ Finset.Icc 1 (M.factorization p), f (p ^ v)) j := by
  have heq : (∑ n ∈ divisorOmegaFiber M P D j, f n) =
      ∑ e ∈ boundedExponentFiber M P D j, e.prod (fun p v => f (p ^ v)) := by
    unfold divisorOmegaFiber boundedExponentFiber
    refine Finset.sum_bij'
      (fun n _ => n.factorization)
      (fun e _ => e.prod (fun p v => p ^ v)) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnM, hnP, hnJ⟩ := Finset.mem_filter.mp hn
      have hdiv := Nat.dvd_of_mem_divisors hnM
      have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero hM hdiv
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_Iic.mpr ((Nat.factorization_le_iff_dvd hn0 hM).mpr hdiv)
      · simpa only [Nat.support_factorization] using And.intro hnP hnJ
    · intro e he
      obtain ⟨heM, heP, heJ⟩ := Finset.mem_filter.mp he
      have hele : e ≤ M.factorization := Finset.mem_Iic.mp heM
      have hdiv := Nat.prod_pow_dvd_of_le_factorization hele
      have hfac := Nat.factorization_prod_pow_eq_self_of_le_factorization hele
      apply Finset.mem_filter.mpr
      constructor
      · exact Nat.mem_divisors.mpr ⟨hdiv, hM⟩
      · have hs : (e.prod (fun p v => p ^ v)).primeFactors = e.support := by
          rw [← Nat.support_factorization, hfac]
        simpa only [hs] using And.intro heP heJ
    · intro n hn
      have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn).1
      exact Nat.prod_factorization_pow_eq_self (ne_zero_of_dvd_ne_zero hM hdiv)
    · intro e he
      exact Nat.factorization_prod_pow_eq_self_of_le_factorization
        (Finset.mem_Iic.mp (Finset.mem_filter.mp he).1)
    · intro n hn
      have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn).1
      exact hf.multiplicative_factorization f (ne_zero_of_dvd_ne_zero hM hdiv)
  rw [heq]
  unfold boundedExponentFiber
  exact sum_bounded_profiles_eq_coefficient M.factorization P D j
    (fun p v => f (p ^ v)) (fun p => by simp [hf.map_one])

/-- Local prime-power masses suffice for the natural-number fiber sum.
Neither a local Gaussian bound nor a collision statement is assumed. -/
theorem multiplicativeFiber_le (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (hf0 : ∀ n, 0 ≤ f n) (N : ℕ) (P D : Finset ℕ)
    (c U : ℕ → ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hlocal : ∀ p ∈ P, ∀ V : ℕ, (∑ v ∈ Finset.range V, f (p ^ (v + 1))) ≤ c p)
    (hbad : ∀ p ∈ P ∩ D, 1 + c p ≤ U p)
    (hsum : (∑ p ∈ P, c p) ≤ Q) (j : ℕ) :
    (∑ n ∈ smoothOmegaFiber N P D j, f n) ≤
      (∏ p ∈ P ∩ D, U p) * (Q ^ j / (j.factorial : ℝ)) := by
  have hsub : smoothOmegaFiber N P D j ⊆ divisorOmegaFiber N.factorial P D j := by
    intro n hn
    obtain ⟨hnN, hnP⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN'⟩ := Finset.mem_Icc.mp hnN
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.dvd_factorial (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) hnN',
        Nat.factorial_ne_zero N⟩, hnP⟩
  have hstart := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn hnot => hf0 n)
  rw [divisorFiber_profile_eq f hf N.factorial (Nat.factorial_ne_zero N) P D j] at hstart
  apply hstart.trans
  apply restrictedSupportCoefficient_le
  · intro p hp
    exact Finset.sum_nonneg (fun v hv => hf0 _)
  · exact hQ
  · intro p hp
    rw [sum_Icc_one_eq_sum_range_succ]
    exact (add_le_add le_rfl (hlocal p (Finset.mem_inter.mp hp).1 _)).trans (hbad p hp)
  · have hc0 : ∀ p ∈ P, 0 ≤ c p := by
      intro p hp
      have hh := hlocal p hp 0
      simpa using hh
    calc
      _ ≤ ∑ p ∈ P \ D, c p := by
        apply Finset.sum_le_sum
        intro p hp
        rw [sum_Icc_one_eq_sum_range_succ]
        exact hlocal p (Finset.mem_sdiff.mp hp).1 _
      _ ≤ ∑ p ∈ P, c p := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun p hp hnot => hc0 p hp)
      _ ≤ Q := hsum

/-- The actual weight tilted by the size of the number. -/
def tiltedTotientWeight (σ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ σ * epsTotientWeight n

theorem tiltedTotientWeight_nonneg (σ : ℝ) (n : ℕ) :
    0 ≤ tiltedTotientWeight σ n := by
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ) (epsTotientWeight_nonneg n)

def tiltedTotientAF (σ : ℝ) : ArithmeticFunction ℝ :=
  ⟨tiltedTotientWeight σ, by simp [tiltedTotientWeight, epsTotientWeight]⟩

theorem tiltedTotientAF_isMultiplicative (σ : ℝ) :
    (tiltedTotientAF σ).IsMultiplicative := by
  constructor
  · simp [tiltedTotientAF, tiltedTotientWeight, epsTotientWeight]
  · intro m n hcop
    have hg := epsTotientAF_isMultiplicative.map_mul_of_coprime hcop
    change epsTotientWeight (m * n) = epsTotientWeight m * epsTotientWeight n at hg
    change tiltedTotientWeight σ (m * n) = tiltedTotientWeight σ m * tiltedTotientWeight σ n
    unfold tiltedTotientWeight
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), hg]
    ring

theorem tiltedTotientWeight_prime_pow {p : ℕ} (hp : p.Prime) (σ : ℝ) (e : ℕ) :
    tiltedTotientWeight σ (p ^ (e + 1)) =
      (((p : ℝ) ^ σ) * (p : ℝ) / ((p : ℝ) - 1) ^ 2) *
        (((p : ℝ) ^ σ) / (p : ℝ)) ^ e := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have hh : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  unfold tiltedTotientWeight
  rw [Nat.cast_pow, ← Real.rpow_pow_comm hp0.le σ (e + 1), epsTotientWeight_prime_pow hp]
  simp only [pow_succ, div_pow, inv_pow]
  field_simp [hp0.ne', hp1] <;> ring

theorem sum_tiltedTotientWeight_prime_pow_le {p : ℕ} (hp : p.Prime)
    (σ : ℝ) (hσ : σ ≤ 1 / 4) (V : ℕ) :
    (∑ e ∈ Finset.range V, tiltedTotientWeight σ (p ^ (e + 1))) ≤
      tiltLocalMass (p : ℝ) ((p : ℝ) ^ σ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hq0 : (0 : ℝ) ≤ ((p : ℝ) ^ σ) / (p : ℝ) := by positivity
  have hq1 : ((p : ℝ) ^ σ) / (p : ℝ) < 1 :=
    (rpow_div_le_three_fifths hp2 hσ).trans_lt (by norm_num)
  have hd : (1 : ℝ) - ((p : ℝ) ^ σ) / (p : ℝ) ≠ 0 := by linarith
  simp_rw [tiltedTotientWeight_prime_pow hp σ]
  rw [← Finset.mul_sum]
  calc
    _ ≤ (((p : ℝ) ^ σ) * (p : ℝ) / ((p : ℝ) - 1) ^ 2) *
        (1 / (1 - ((p : ℝ) ^ σ) / (p : ℝ))) :=
      mul_le_mul_of_nonneg_left (LambertDigits.Arithmetic.Model.moment_geometric_sum_le hq0 hq1 V) (by positivity)
    _ = tiltLocalMass (p : ℝ) ((p : ℝ) ^ σ) := by
      unfold tiltLocalMass
      field_simp [hp0.ne', hp1, hd] <;> ring

/-- The finite natural-number fiber step (4.6), under the explicitly
stated first and second Mertens sums. -/
theorem smoothOmegaFiber_tilted_bound (N : ℕ) (P D : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (σ Q : ℝ)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 4) (hQ : 0 ≤ Q)
    (hlog : ∀ p ∈ P, Real.log (p : ℝ) * σ ≤ 1 / 2)
    (hprime : (∑ p ∈ P, 1 / (p : ℝ)) +
      2 * σ * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) + 50 ≤ Q) (j : ℕ) :
    (∑ n ∈ smoothOmegaFiber N P D j, tiltedTotientWeight σ n) ≤
      (∏ p ∈ P ∩ D, ((p : ℝ) / ((p : ℝ) - 1)) ^ 24) *
        (Q ^ j / (j.factorial : ℝ)) := by
  apply multiplicativeFiber_le (tiltedTotientAF σ) (tiltedTotientAF_isMultiplicative σ)
    (tiltedTotientWeight_nonneg σ) N P D
    (fun p => tiltLocalMass (p : ℝ) ((p : ℝ) ^ σ))
    (fun p => ((p : ℝ) / ((p : ℝ) - 1)) ^ 24) Q hQ
  · intro p hp V
    exact sum_tiltedTotientWeight_prime_pow_le (hP p hp) σ hσ V
  · intro p hp
    have hpP := (Finset.mem_inter.mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hpP).two_le
    exact (tilted_prime_mass_bound hp2 hσ0 hσ (hlog p hpP)).2.1
  · exact (sum_tilted_prime_mass_le P hP σ hσ0 hσ hlog).trans hprime

#print axioms smoothOmegaFiber_tilted_bound
#check smoothOmegaFiber_tilted_bound

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.MertensCoefficients
-/

/-!
# Mertens supplies the natural-number coefficient fibers

The reciprocal-prime sum and logarithmically weighted prime sum come
from the unchanged existing Mertens libraries. Common prime divisors
are captured by `primeRatio d`. All bounds are real; the prime set
actually used is `(⌊v⌋₊).primesLE`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

theorem log_ge_two_of_eight_le {v : ℝ} (hv : 8 ≤ v) : 2 ≤ Real.log v := by
  have hv0 : 0 < v := by linarith
  apply (Real.le_log_iff_exp_le hv0).mpr
  have he : Real.exp (2 : ℝ) < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hbound := Real.exp_one_lt_d9
    have hpos := Real.exp_pos (1 : ℝ)
    nlinarith [mul_self_lt_mul_self hpos.le hbound]
  exact he.le.trans hv

theorem band_tilt_parameters {v : ℝ} (hv : 8 ≤ v) :
    0 ≤ 1 / (2 * Real.log v) ∧ 1 / (2 * Real.log v) ≤ 1 / 4 ∧
      ∀ p ∈ (⌊v⌋₊).primesLE,
        Real.log (p : ℝ) * (1 / (2 * Real.log v)) ≤ 1 / 2 := by
  have hl := log_ge_two_of_eight_le hv
  have hl0 : 0 < Real.log v := by linarith
  have hσ0 : 0 ≤ 1 / (2 * Real.log v) := by positivity
  refine ⟨hσ0, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 2 * Real.log v)).mpr
    linarith
  · intro p hp
    have hpm := Nat.mem_primesLE.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpm.2.pos
    have hpv : (p : ℝ) ≤ v :=
      (Nat.cast_le.mpr hpm.1).trans (Nat.floor_le (by linarith))
    have hlog := Real.log_le_log hp0 hpv
    calc
      _ ≤ Real.log v * (1 / (2 * Real.log v)) := mul_le_mul_of_nonneg_right hlog hσ0
      _ = 1 / 2 := by field_simp [hl0.ne']

private theorem primeReciprocal_mono {a b : ℝ} (hab : a ≤ b) :
    LambertDigits.Arithmetic.Model.primeReciprocal a ≤ LambertDigits.Arithmetic.Model.primeReciprocal b := by
  unfold LambertDigits.Arithmetic.Model.primeReciprocal PrimeGapNormality.Prime.mertensPrimeReciprocalSum
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Nat.primesLE_mono (Nat.floor_mono hab)) (fun p hp hnot => by positivity)

theorem primeReciprocal_eq_sum (v : ℝ) :
    LambertDigits.Arithmetic.Model.primeReciprocal v = ∑ p ∈ (⌊v⌋₊).primesLE, 1 / (p : ℝ) := by
  simp only [LambertDigits.Arithmetic.Model.primeReciprocal,
    PrimeGapNormality.Prime.mertensPrimeReciprocalSum, one_div]

/-- A single upper Mertens-II error applies throughout `v ≥ 8`,
including all small band boundaries. -/
theorem exists_uniform_primeReciprocal_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : ℝ, 8 ≤ v →
      (∑ p ∈ (⌊v⌋₊).primesLE, 1 / (p : ℝ)) ≤ Real.log (Real.log v) + C := by
  obtain ⟨B, hB⟩ := LambertDigits.Arithmetic.Model.mertens_threshold
  obtain ⟨X₀, hX₀, hX⟩ := hB 1 (by norm_num)
  let C := max 1 (max (B + 1) (LambertDigits.Arithmetic.Model.primeReciprocal X₀))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCB : B + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCX : LambertDigits.Arithmetic.Model.primeReciprocal X₀ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC1, ?_⟩
  intro v hv
  rw [← primeReciprocal_eq_sum]
  by_cases hlarge : X₀ ≤ v
  · have hh := (abs_le.mp (hX v hlarge)).2
    linarith
  · have hvX : v ≤ X₀ := (lt_of_not_ge hlarge).le
    have hmono := primeReciprocal_mono hvX
    have hloglog : 0 ≤ Real.log (Real.log v) :=
      Real.log_nonneg (by have := log_ge_two_of_eight_le hv; linarith)
    linarith

/-- The upper Mertens-I bound with a fixed constant, coarsely chosen
as 5 here, suffices for the size tilt. -/
theorem prime_log_sum_le_five_log {v : ℝ} (hv : 8 ≤ v) :
    (∑ p ∈ (⌊v⌋₊).primesLE, Real.log (p : ℝ) / (p : ℝ)) ≤ 5 * Real.log v := by
  have hv0 : 0 ≤ v := by linarith
  have hfloor : 0 < ⌊v⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfloorR : (0 : ℝ) < (⌊v⌋₊ : ℝ) := by exact_mod_cast hfloor
  have hh := PrimeGapNormality.Prime.mertensPrimeLogOverSum_le_log_add hfloor
  unfold PrimeGapNormality.Prime.mertensPrimeLogOverSum at hh
  have hlog := Real.log_le_log hfloorR (Nat.floor_le hv0)
  have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    norm_num at ht
    exact ht
  have hlogv := log_ge_two_of_eight_le hv
  linarith

/-- The product over common prime divisors that actually occur is
at most the full Euler quotient of `d`, in every fixed power. -/
theorem badPrimeProduct_le_primeRatio (P : Finset ℕ) (d t : ℕ) :
    (∏ p ∈ P ∩ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ t) ≤ primeRatio d ^ t := by
  unfold primeRatio
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).2).two_le
    exact pow_nonneg (zero_le_one.trans (ratio_ge_one hp2)) t
  · intro p hp hnot
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact one_le_pow₀ (ratio_ge_one hp2)

private theorem mertens_coefficient_inputs (C : ℝ) (hC : 1 ≤ C)
    (hrec : ∀ v : ℝ, 8 ≤ v →
      (∑ p ∈ (⌊v⌋₊).primesLE, 1 / (p : ℝ)) ≤ Real.log (Real.log v) + C)
    {x v : ℝ} (hv : 8 ≤ v) (hvx : v ≤ x) :
    0 ≤ Real.log (Real.log x) + (C + 59) ∧
      (∑ p ∈ (⌊v⌋₊).primesLE, 1 / (p : ℝ)) + 14 ≤
        Real.log (Real.log x) + (C + 59) ∧
      (∑ p ∈ (⌊v⌋₊).primesLE, 1 / (p : ℝ)) +
        2 * (1 / (2 * Real.log v)) *
          (∑ p ∈ (⌊v⌋₊).primesLE, Real.log (p : ℝ) / (p : ℝ)) + 50 ≤
        Real.log (Real.log x) + (C + 59) := by
  have hv0 : 0 < v := by linarith
  have hlv := log_ge_two_of_eight_le hv
  have hlv0 : 0 < Real.log v := by linarith
  have hlx := log_ge_two_of_eight_le (hv.trans hvx)
  have hloglog_mono : Real.log (Real.log v) ≤ Real.log (Real.log x) :=
    Real.log_le_log hlv0 (Real.log_le_log hv0 hvx)
  have hrec' : (∑ p ∈ (⌊v⌋₊).primesLE, 1 / (p : ℝ)) ≤
      Real.log (Real.log x) + C := (hrec v hv).trans (add_le_add hloglog_mono (le_refl C))
  have hloglog_nonneg : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
  have hscale : 2 * (1 / (2 * Real.log v)) *
      (∑ p ∈ (⌊v⌋₊).primesLE, Real.log (p : ℝ) / (p : ℝ)) ≤ 5 := by
    calc
      _ ≤ 2 * (1 / (2 * Real.log v)) * (5 * Real.log v) :=
        mul_le_mul_of_nonneg_left (prime_log_sum_le_five_log hv) (by positivity)
      _ = 5 := by field_simp [hlv0.ne']
  constructor
  · linarith
  constructor <;> linarith

/-- The two actual natural-number fibers with a common constant.
All prime sums and common-prime-divisor factors are supplied.
The theorem holds for every finite number bound `N` and all `8 ≤ v ≤ x`. -/
theorem exists_mertens_weighted_coefficients :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ x v : ℝ, 8 ≤ v → v ≤ x → ∀ N d j : ℕ,
      ((∑ n ∈ smoothOmegaFiber N (⌊v⌋₊).primesLE d.primeFactors j,
          epsTotientWeight n) ≤
        primeRatio d ^ 3 * ((Real.log (Real.log x) + C₀) ^ j / (j.factorial : ℝ))) ∧
      ((∑ n ∈ smoothOmegaFiber N (⌊v⌋₊).primesLE d.primeFactors j,
          tiltedTotientWeight (1 / (2 * Real.log v)) n) ≤
        primeRatio d ^ 24 * ((Real.log (Real.log x) + C₀) ^ j / (j.factorial : ℝ))) := by
  obtain ⟨C, hC, hrec⟩ := exists_uniform_primeReciprocal_bound
  refine ⟨C + 59, by linarith, ?_⟩
  intro x v hv hvx N d j
  have hin := mertens_coefficient_inputs C hC hrec hv hvx
  have hQ := hin.1
  have hP : ∀ p ∈ (⌊v⌋₊).primesLE, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hparams := band_tilt_parameters hv
  constructor
  · have hh := smoothOmegaFiber_totient_bound N (⌊v⌋₊).primesLE d.primeFactors
      hP (Real.log (Real.log x) + (C + 59)) hin.1 hin.2.1 j
    exact hh.trans (mul_le_mul_of_nonneg_right
      (badPrimeProduct_le_primeRatio (⌊v⌋₊).primesLE d 3) (by positivity))
  · have hh := smoothOmegaFiber_tilted_bound N (⌊v⌋₊).primesLE d.primeFactors hP
      (1 / (2 * Real.log v)) (Real.log (Real.log x) + (C + 59))
      hparams.1 hparams.2.1 hin.1 hparams.2.2 hin.2.2 j
    exact hh.trans (mul_le_mul_of_nonneg_right
      (badPrimeProduct_le_primeRatio (⌊v⌋₊).primesLE d 24) (by positivity))

theorem cubeRoot_bounds_of_large {x : ℝ} (hx : 512 ≤ x) :
    8 ≤ x ^ ((1 : ℝ) / 3) ∧ x ^ ((1 : ℝ) / 3) ≤ x := by
  have hroot : (512 : ℝ) ^ ((1 : ℝ) / 3) = 8 := by
    rw [show (512 : ℝ) = (8 : ℝ) ^ (3 : ℕ) by norm_num,
      show (1 : ℝ) / 3 = (3 : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (3 : ℕ) ≠ 0)
  constructor
  · have hh := Real.rpow_le_rpow (show (0 : ℝ) ≤ 512 by norm_num) hx
      (show (0 : ℝ) ≤ (1 : ℝ) / 3 by norm_num)
    simpa only [hroot] using hh
  · calc
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = x := Real.rpow_one x

/-- Endpoints (4.7) and (4.6) in the form used here, with a common fixed
threshold for all real `x` and no Mertens parameter in the theorem statement. -/
theorem exists_coefficients_46_47 :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ x : ℝ, 512 ≤ x →
      (∀ N d j : ℕ,
        (∑ n ∈ smoothOmegaFiber N (⌊x ^ ((1 : ℝ) / 3)⌋₊).primesLE d.primeFactors j,
          epsTotientWeight n) ≤
            primeRatio d ^ 3 * ((Real.log (Real.log x) + C₀) ^ j / (j.factorial : ℝ))) ∧
      (∀ v : ℝ, 8 ≤ v → v ≤ x → ∀ N d j : ℕ,
        (∑ n ∈ smoothOmegaFiber N (⌊v⌋₊).primesLE d.primeFactors j,
          tiltedTotientWeight (1 / (2 * Real.log v)) n) ≤
            primeRatio d ^ 24 * ((Real.log (Real.log x) + C₀) ^ j / (j.factorial : ℝ))) := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_mertens_weighted_coefficients
  refine ⟨C₀, hC₀, ?_⟩
  intro x hx
  have hroot := cubeRoot_bounds_of_large hx
  constructor
  · intro N d j
    exact (hC x (x ^ ((1 : ℝ) / 3)) hroot.1 hroot.2 N d j).1
  · intro v hv hvx N d j
    exact (hC x v hv hvx N d j).2

#print axioms exists_coefficients_46_47
#check exists_coefficients_46_47

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.FiberRegrouping
-/

/-!
# From weighted natural-number fibers to the local Poisson window

Classification by a natural-number prime-factor count is an exact finite
regrouping. It assumes no independence of arithmetic functions: only
previously established upper fiber weights are used.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Pairs.EqualValues

def labelMass (S : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ a ∈ S.filter (fun a => f a = j), w a

theorem sum_weighted_labels (S : Finset ℕ) (f : ℕ → ℕ)
    (w : ℕ → ℝ) (v : ℕ → ℝ) :
    (∑ a ∈ S, w a * v (f a)) =
      ∑ j ∈ S.image f, labelMass S f w j * v j := by
  have hmap : ∀ a ∈ S, f a ∈ S.image f :=
    fun a ha => mem_image.mpr ⟨a, ha, rfl⟩
  calc
    _ = ∑ j ∈ S.image f, ∑ a ∈ S.filter (fun a => f a = j), w a * v (f a) :=
      (sum_fiberwise_of_maps_to hmap (fun a => w a * v (f a))).symm
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      unfold labelMass
      rw [sum_mul]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]

theorem sum_filtered_labels (S : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ)
    (R : ℕ → Prop) :
    (∑ a ∈ S.filter (fun a => R (f a)), w a) =
      ∑ j ∈ (S.image f).filter R, labelMass S f w j := by
  have hh := sum_weighted_labels S f w (fun j => if R j then 1 else 0)
  simpa only [sum_filter, mul_ite, mul_one, mul_zero] using hh

/-- Exact two-dimensional fiber decomposition before any analytic majorization. -/
theorem sum_filtered_label_pairs (I J : Finset ℕ) (f g : ℕ → ℕ)
    (wa wb : ℕ → ℝ) (R : ℕ → ℕ → Prop) :
    (∑ a ∈ I, ∑ b ∈ J.filter (fun b => R (f a) (g b)), wa a * wb b) =
      ∑ j ∈ I.image f, ∑ l ∈ (J.image g).filter (R j),
        labelMass I f wa j * labelMass J g wb l := by
  calc
    _ = ∑ a ∈ I, wa a * (∑ b ∈ J.filter (fun b => R (f a) (g b)), wb b) := by
      simp_rw [mul_sum]
    _ = ∑ a ∈ I, wa a *
        (∑ l ∈ (J.image g).filter (R (f a)), labelMass J g wb l) := by
      apply sum_congr rfl
      intro a ha
      rw [sum_filtered_labels J g wb (R (f a))]
    _ = ∑ j ∈ I.image f, labelMass I f wa j *
        (∑ l ∈ (J.image g).filter (R j), labelMass J g wb l) :=
      sum_weighted_labels I f wa
        (fun j => ∑ l ∈ (J.image g).filter (R j), labelMass J g wb l)
    _ = _ := by simp_rw [mul_sum]

/-- The actual finite integer-pair step: prime-factor fibers bounded
by factorial coefficients yield the local Gaussian bound. -/
theorem labelled_window_gaussian (I J : Finset ℕ) (f g : ℕ → ℕ)
    (wa wb : ℕ → ℝ) (Q h T A D : ℝ)
    (hQ : 2 ≤ Q) (hh0 : 0 ≤ h) (hh : h ≤ 100 * Q)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hwa : ∀ a ∈ I, 0 ≤ wa a)
    (hα : ∀ j ∈ I.image f, labelMass I f wa j ≤ A * poissonCoefficient Q j)
    (hβ : ∀ l ∈ J.image g, labelMass J g wb l ≤ D * poissonCoefficient Q l) :
    (∑ a ∈ I, ∑ b ∈ J.filter
      (fun b => |((g b : ℝ) - (f a : ℝ)) - h| ≤ T), wa a * wb b) ≤
      (2 * A * D * (2 * T + 1) / Real.sqrt Q) *
        Real.exp (2 * Q - h ^ 2 / (20000 * Q) + T / 144) := by
  rw [sum_filtered_label_pairs I J f g wa wb
    (fun j l => |((l : ℝ) - (j : ℝ)) - h| ≤ T)]
  apply finite_poisson_window_gaussian (I.image f)
    (fun j => (J.image g).filter (fun l => |((l : ℝ) - (j : ℝ)) - h| ≤ T))
    (labelMass I f wa) (labelMass J g wb) Q h T A D
    hQ hh0 hh hT hA hD
  · intro j hj
    exact sum_nonneg (fun a ha => hwa a (mem_filter.mp ha).1)
  · exact hα
  · intro j hj l hl
    exact hβ l (mem_filter.mp hl).1
  · intro j hj l hl
    exact (mem_filter.mp hl).2

#check @LambertDigits.Pairs.EqualValues.labelled_window_gaussian
#print axioms labelled_window_gaussian
end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.NatPoissonFiber
-/

/-!
# A local Gaussian bound for actual pairs of smooth integers

The weighted natural-number fiber theorems are inserted into the established
local Poisson-window theorem. Arbitrary finite pair sets are allowed;
the hypotheses specify only size, smoothness, and the actual window
for the prime-factor counts. The window center may have either sign.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

def smoothNumbers (N : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ P)

theorem mem_smoothNumbers_of_bound {N a : ℕ} {v : ℝ}
    (hv : 0 ≤ v) (ha : 1 ≤ a) (haN : a ≤ N)
    (hsm : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ v) :
    a ∈ smoothNumbers N (⌊v⌋₊).primesLE := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨ha, haN⟩, ?_⟩
  intro p hp
  exact Nat.mem_primesLE.mpr
    ⟨(Nat.le_floor_iff hv).mpr (hsm p hp), Nat.prime_of_mem_primeFactors hp⟩

theorem labelMass_le_smoothOmegaFiber (S : Finset ℕ) (N : ℕ) (P D : Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hS : S ⊆ smoothNumbers N P) (j : ℕ) :
    labelMass S (omegaOutside D) w j ≤ ∑ n ∈ smoothOmegaFiber N P D j, w n := by
  unfold labelMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hnS, hnJ⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnN, hnP⟩ := Finset.mem_filter.mp (hS hnS)
    exact Finset.mem_filter.mpr ⟨hnN, hnP, hnJ⟩
  · intro n hn hnot
    exact hw n

/-- Swapping the two coordinates makes the finite-window theorem
valid also for a negative window center. -/
theorem labelled_window_gaussian_signed (I J : Finset ℕ) (f g : ℕ → ℕ)
    (wa wb : ℕ → ℝ) (Q c T A D : ℝ)
    (hQ : 2 ≤ Q) (hc : |c| ≤ 100 * Q)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hwa : ∀ a ∈ I, 0 ≤ wa a) (hwb : ∀ b ∈ J, 0 ≤ wb b)
    (hα : ∀ j ∈ I.image f, labelMass I f wa j ≤ A * poissonCoefficient Q j)
    (hβ : ∀ l ∈ J.image g, labelMass J g wb l ≤ D * poissonCoefficient Q l) :
    (∑ a ∈ I, ∑ b ∈ J.filter
      (fun b => |((g b : ℝ) - (f a : ℝ)) - c| ≤ T), wa a * wb b) ≤
      (2 * A * D * (2 * T + 1) / Real.sqrt Q) *
        Real.exp (2 * Q - c ^ 2 / (20000 * Q) + T / 144) := by
  by_cases hc0 : 0 ≤ c
  · exact labelled_window_gaussian I J f g wa wb Q c T A D hQ hc0
      (by simpa [abs_of_nonneg hc0] using hc) hT hA hD hwa hα hβ
  · have hc' : c ≤ 0 := (lt_of_not_ge hc0).le
    have hcabs : -c ≤ 100 * Q := by simpa [abs_of_nonpos hc'] using hc
    have hh := labelled_window_gaussian J I g f wb wa Q (-c) T D A
      hQ (neg_nonneg.mpr hc') hcabs hT hD hA hwb hβ hα
    have heq :
        (∑ a ∈ I, ∑ b ∈ J.filter
          (fun b => |((g b : ℝ) - (f a : ℝ)) - c| ≤ T), wa a * wb b) =
        ∑ b ∈ J, ∑ a ∈ I.filter
          (fun a => |((f a : ℝ) - (g b : ℝ)) - (-c)| ≤ T), wb b * wa a := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro a ha
      have hw : |((g b : ℝ) - (f a : ℝ)) - c| =
          |((f a : ℝ) - (g b : ℝ)) - (-c)| := by
        calc
          _ = |-(((f a : ℝ) - (g b : ℝ)) - (-c))| := by congr 1 <;> ring
          _ = _ := abs_neg _
      rw [hw]
      split_ifs <;> ring
    rw [heq]
    simpa only [neg_sq, mul_comm, mul_left_comm, mul_assoc] using hh

theorem sum_pairSet_le_window (E : Finset (ℕ × ℕ)) (I J : Finset ℕ)
    (f g : ℕ → ℕ) (wa wb : ℕ → ℝ) (c T : ℝ)
    (hwa : ∀ a, 0 ≤ wa a) (hwb : ∀ b, 0 ≤ wb b)
    (hE : ∀ ab ∈ E, ab.1 ∈ I ∧ ab.2 ∈ J ∧
      |((g ab.2 : ℝ) - (f ab.1 : ℝ)) - c| ≤ T) :
    (∑ ab ∈ E, wa ab.1 * wb ab.2) ≤
      ∑ a ∈ I, ∑ b ∈ J.filter
        (fun b => |((g b : ℝ) - (f a : ℝ)) - c| ≤ T), wa a * wb b := by
  have hsub : E ⊆ (I ×ˢ J).filter
      (fun ab => |((g ab.2 : ℝ) - (f ab.1 : ℝ)) - c| ≤ T) := by
    intro ab hab
    obtain ⟨ha, hb, hw⟩ := hE ab hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hw⟩
  calc
    _ ≤ ∑ ab ∈ (I ×ˢ J).filter
        (fun ab => |((g ab.2 : ℝ) - (f ab.1 : ℝ)) - c| ≤ T), wa ab.1 * wb ab.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ab hab hnot =>
        mul_nonneg (hwa ab.1) (hwb ab.2))
    _ = _ := by
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_filter]

/-- A common coefficient parameter requiring no extra assumptions supplies
the Gaussian majorant for every actual finite set of smooth integer pairs.
`c` is any real window center, so both collision signs are included. -/
theorem exists_natPair_window_gaussian :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ x : ℝ, 512 ≤ x → 1 ≤ Real.log (Real.log x) →
      ∀ v : ℝ, 8 ≤ v → v ≤ x → ∀ N M d : ℕ, ∀ E : Finset (ℕ × ℕ),
      ∀ c T : ℝ, 0 ≤ T → |c| ≤ 100 * (Real.log (Real.log x) + C₀) →
      (∀ ab ∈ E,
        ab.1 ∈ smoothNumbers N (⌊v⌋₊).primesLE ∧
        ab.2 ∈ smoothNumbers M (⌊x ^ ((1 : ℝ) / 3)⌋₊).primesLE ∧
        |((omegaOutside d.primeFactors ab.2 : ℝ) -
          (omegaOutside d.primeFactors ab.1 : ℝ)) - c| ≤ T) →
      (∑ ab ∈ E, tiltedTotientWeight (1 / (2 * Real.log v)) ab.1 *
        epsTotientWeight ab.2) ≤
        (2 * primeRatio d ^ 27 * (2 * T + 1) /
          Real.sqrt (Real.log (Real.log x) + C₀)) *
        Real.exp (2 * (Real.log (Real.log x) + C₀) -
          c ^ 2 / (20000 * (Real.log (Real.log x) + C₀)) + T / 144) := by
  obtain ⟨C₀, hC₀, hcoeff⟩ := exists_coefficients_46_47
  refine ⟨C₀, hC₀, ?_⟩
  intro x hx hlambda v hv hvx N M d E c T hT hc hE
  let Q := Real.log (Real.log x) + C₀
  let σ := 1 / (2 * Real.log v)
  let I := smoothNumbers N (⌊v⌋₊).primesLE
  let J := smoothNumbers M (⌊x ^ ((1 : ℝ) / 3)⌋₊).primesLE
  have hQ : 2 ≤ Q := by dsimp [Q]; linarith
  have hr0 : 0 ≤ primeRatio d := zero_le_one.trans (primeRatio_ge_one d)
  have hα : ∀ j ∈ I.image (omegaOutside d.primeFactors),
      labelMass I (omegaOutside d.primeFactors) (tiltedTotientWeight σ) j ≤
        primeRatio d ^ 24 * poissonCoefficient Q j := by
    intro j hj
    have hm := labelMass_le_smoothOmegaFiber I N (⌊v⌋₊).primesLE d.primeFactors
      (tiltedTotientWeight σ) (tiltedTotientWeight_nonneg σ) (fun a ha => ha) j
    exact hm.trans (by
      simpa only [poissonCoefficient] using (hcoeff x hx).2 v hv hvx N d j)
  have hβ : ∀ j ∈ J.image (omegaOutside d.primeFactors),
      labelMass J (omegaOutside d.primeFactors) epsTotientWeight j ≤
        primeRatio d ^ 3 * poissonCoefficient Q j := by
    intro j hj
    have hm := labelMass_le_smoothOmegaFiber J M
      (⌊x ^ ((1 : ℝ) / 3)⌋₊).primesLE d.primeFactors epsTotientWeight
      epsTotientWeight_nonneg (fun a ha => ha) j
    exact hm.trans (by simpa only [poissonCoefficient] using (hcoeff x hx).1 M d j)
  have hh := labelled_window_gaussian_signed I J
    (omegaOutside d.primeFactors) (omegaOutside d.primeFactors)
    (tiltedTotientWeight σ) epsTotientWeight Q c T
    (primeRatio d ^ 24) (primeRatio d ^ 3) hQ hc hT (by positivity) (by positivity)
    (fun a ha => tiltedTotientWeight_nonneg σ a)
    (fun b hb => epsTotientWeight_nonneg b) hα hβ
  have hpref : 2 * primeRatio d ^ 24 * primeRatio d ^ 3 = 2 * primeRatio d ^ 27 := by
    calc
      _ = 2 * (primeRatio d ^ 24 * primeRatio d ^ 3) := by ring
      _ = _ := by rw [← pow_add]
  apply (sum_pairSet_le_window E I J
    (omegaOutside d.primeFactors) (omegaOutside d.primeFactors)
    (tiltedTotientWeight σ) epsTotientWeight c T
    (tiltedTotientWeight_nonneg σ) epsTotientWeight_nonneg hE).trans
  simpa only [hpref] using hh

#print axioms exists_natPair_window_gaussian
#check exists_natPair_window_gaussian

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.Rankin
-/

/-!
# Size Rankin only for the smooth prefix factor

The local prime-factor count is not estimated here. Exponential band
decay comes solely from the size of the smooth prefix after removing
the common divisor. Written proof, (7.2).
-/
noncomputable section
open scoped BigOperators Classical
namespace LambertDigits.Pairs.EqualValues

/-- The common divisor costs at most half of the smooth band decay. -/
theorem smooth_factor_log_lower {x y d a : ℝ}
    (hx : 0 < x) (hy : 1 < y) (hd : 0 < d) (ha : 0 < a)
    (hdX : d ≤ x ^ (1 / 6 : ℝ))
    (hlarge : x ^ (1 / 3 : ℝ) / y ^ 3 < d * a) :
    Real.log x / 6 - 3 * Real.log y ≤ Real.log a := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hleft : 0 < x ^ (1 / 3 : ℝ) / y ^ 3 := by positivity
  have hl := Real.log_lt_log hleft hlarge
  rw [Real.log_div (by positivity : x ^ (1 / 3 : ℝ) ≠ 0)
    (by positivity : y ^ 3 ≠ 0), Real.log_rpow hx,
    Real.log_pow, Real.log_mul hd.ne' ha.ne'] at hl
  have hld := Real.log_le_log hd hdX
  rw [Real.log_rpow hx] at hld
  linarith

theorem smooth_factor_rankin_one {x y d a : ℝ}
    (hx : 0 < x) (hy : 1 < y) (hd : 0 < d) (ha : 0 < a)
    (hdX : d ≤ x ^ (1 / 6 : ℝ))
    (hlarge : x ^ (1 / 3 : ℝ) / y ^ 3 < d * a) :
    1 ≤ Real.exp (1 / 2 - (Real.log x / Real.log y) / 36) *
      a ^ (1 / (6 * Real.log y)) := by
  have hl := smooth_factor_log_lower hx hy hd ha hdX hlarge
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have he : (Real.log x / Real.log y) / 36 - 1 / 2 ≤
      Real.log a * (1 / (6 * Real.log y)) := by
    calc
      _ = (Real.log x / 6 - 3 * Real.log y) / (6 * Real.log y) := by
        field_simp [hlogy.ne']
        <;> ring
      _ ≤ Real.log a / (6 * Real.log y) :=
        div_le_div_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (Real.exp_pos (1 / 2 - (Real.log x / Real.log y) / 36)).le
  have hone : Real.exp (1 / 2 - (Real.log x / Real.log y) / 36) *
      Real.exp ((Real.log x / Real.log y) / 36 - 1 / 2) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  rw [hone] at hh
  simpa only [Real.rpow_def_of_pos ha] using hh

/-- A weighted pointwise Rankin comparison, usable before any finite sum. -/
theorem smooth_factor_rankin_weight {x y d a w : ℝ}
    (hx : 0 < x) (hy : 1 < y) (hd : 0 < d) (ha : 0 < a)
    (hdX : d ≤ x ^ (1 / 6 : ℝ))
    (hlarge : x ^ (1 / 3 : ℝ) / y ^ 3 < d * a) (hw : 0 ≤ w) :
    w ≤ Real.exp (1 / 2 - (Real.log x / Real.log y) / 36) *
      (a ^ (1 / (6 * Real.log y)) * w) := by
  have hh := mul_le_mul_of_nonneg_right
    (smooth_factor_rankin_one hx hy hd ha hdX hlarge) hw
  simpa only [one_mul, mul_assoc] using hh

theorem band_tilt_cube (y : ℝ) :
    1 / (2 * Real.log (y ^ 3)) = 1 / (6 * Real.log y) := by
  rw [Real.log_pow]
  congr 1
  ring

/-- A natural-number smooth factor with exactly the previously defined tilt weight. -/
theorem smooth_factor_rankin_nat {x y : ℝ} {d A : ℕ}
    (hx : 0 < x) (hy : 1 < y) (hd : d ≠ 0) (hA : A ≠ 0)
    (hdX : (d : ℝ) ≤ x ^ (1 / 6 : ℝ))
    (hlarge : x ^ (1 / 3 : ℝ) / y ^ 3 < (d : ℝ) * (A : ℝ)) :
    epsTotientWeight A ≤ Real.exp (1 / 2 - (Real.log x / Real.log y) / 36) *
      tiltedTotientWeight (1 / (2 * Real.log (y ^ 3))) A := by
  rw [band_tilt_cube]
  exact smooth_factor_rankin_weight hx hy (by exact_mod_cast Nat.pos_of_ne_zero hd)
    (by exact_mod_cast Nat.pos_of_ne_zero hA) hdX hlarge (epsTotientWeight_nonneg A)

#check @LambertDigits.Pairs.EqualValues.smooth_factor_rankin_nat
#print axioms smooth_factor_rankin_nat
end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.DivisorWeight
-/

/-!
# The weight of common prime divisors

The finite divisor sum in (7.3) is established for every natural-number
exponent. The prime-power sums are bounded by actual geometric series;
the target inequality has no further assumption.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Pairs.EqualValues
open LambertDigits.Arithmetic.Model

def ratioPowerProfile (t p v : ℕ) : ℝ :=
  if v = 0 then 1 else ((p : ℝ) / ((p : ℝ) - 1)) ^ t

def ratioPowerAF (t : ℕ) : ArithmeticFunction ℝ :=
  momentProfileAF (ratioPowerProfile t)

theorem ratioPowerAF_apply (t : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ratioPowerAF t n = primeRatio n ^ t := by
  rw [ratioPowerAF, momentProfileAF_apply hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  unfold primeRatio
  rw [← prod_pow]
  apply prod_congr rfl
  intro p hp
  have hv : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
  simp [ratioPowerProfile, ne_of_gt hv]

theorem ratioPowerProfile_nonneg (t p v : ℕ) (hp : p.Prime) :
    0 ≤ ratioPowerProfile t p v := by
  unfold ratioPowerProfile
  split_ifs
  · norm_num
  · exact pow_nonneg (zero_le_one.trans
      (ratio_ge_one (by exact_mod_cast hp.two_le))) t

theorem ratioPower_local_sum_le (t : ℕ) {p : ℕ} (hp : p.Prime) (V : ℕ) :
    (∑ v ∈ range (V + 1), ratioPowerProfile t p v / (p : ℝ) ^ v) ≤
      ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1) := by
  let r : ℝ := (p : ℝ) / ((p : ℝ) - 1)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hd : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hr : 1 ≤ r := ratio_ge_one hp2
  have hpow : 1 ≤ r ^ t := one_le_pow₀ hr
  have h0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have h1 : 1 / (p : ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
  have heval (v : ℕ) : ratioPowerProfile t p (v + 1) / (p : ℝ) ^ (v + 1) =
      (r ^ t / (p : ℝ)) * (1 / (p : ℝ)) ^ v := by
    simp only [ratioPowerProfile, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      if_false, div_pow, one_pow, pow_succ, r]
    field_simp
  rw [sum_range_succ']
  simp_rw [heval]
  simp only [ratioPowerProfile, if_true, pow_zero, div_one]
  rw [← mul_sum]
  have hg := mul_le_mul_of_nonneg_left (moment_geometric_sum_le h0 h1 V)
    (div_nonneg (pow_nonneg (zero_le_one.trans hr) t) hp0.le)
  have hid : (r ^ t / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) =
      r ^ t / ((p : ℝ) - 1) := by field_simp
  rw [hid] at hg
  have hrid : r = 1 + 1 / ((p : ℝ) - 1) := by
    dsimp [r]
    field_simp
    ring
  calc
    _ ≤ r ^ t / ((p : ℝ) - 1) + 1 := add_le_add hg le_rfl
    _ ≤ r ^ t / ((p : ℝ) - 1) + r ^ t := add_le_add le_rfl hpow
    _ = r ^ t * (1 + 1 / ((p : ℝ) - 1)) := by ring
    _ = r ^ (t + 1) := by rw [← hrid, pow_succ]
    _ = _ := rfl

/-- The complete common-prime-divisor factor occurring in the local fiber. -/
theorem divisor_primeRatio_pow_sum_le (t : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, primeRatio d ^ t / (d : ℝ)) ≤ primeRatio n ^ (t + 1) := by
  let f := momentReciprocalAF (ratioPowerAF t)
  have hmult : f.IsMultiplicative :=
    momentReciprocalAF_isMultiplicative (momentProfileAF_isMultiplicative _)
  have heq : (∑ d ∈ n.divisors, primeRatio d ^ t / (d : ℝ)) =
      ∑ d ∈ n.divisors, f d := by
    apply sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn (Nat.dvd_of_mem_divisors hd)
    simp only [f, momentReciprocalAF_apply, ratioPowerAF_apply t hd0]
  rw [heq, moment_divisor_product hmult hn]
  unfold primeRatio
  rw [← prod_pow]
  apply prod_le_prod₀
  · intro p hp
    apply sum_nonneg
    intro v hv
    simp only [f, momentReciprocalAF_apply, ratioPowerAF,
      momentProfileAF_prime_pow (ratioPowerProfile t) (fun _ => by simp [ratioPowerProfile])
        (Nat.prime_of_mem_primeFactors hp), Nat.cast_pow]
    exact div_nonneg (ratioPowerProfile_nonneg t p v (Nat.prime_of_mem_primeFactors hp))
      (pow_nonneg (Nat.cast_nonneg p) v)
  · intro p hp
    simp only [f, momentReciprocalAF_apply, ratioPowerAF,
      momentProfileAF_prime_pow (ratioPowerProfile t) (fun _ => by simp [ratioPowerProfile])
        (Nat.prime_of_mem_primeFactors hp), Nat.cast_pow]
    exact ratioPower_local_sum_le t (Nat.prime_of_mem_primeFactors hp) _

#check @LambertDigits.Pairs.EqualValues.divisor_primeRatio_pow_sum_le
#print axioms divisor_primeRatio_pow_sum_le
end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.BandCoefficients
-/

/-!
# From actual band witnesses to weighted Poisson fibers

First comes exact regrouping by the common divisor. The actual finite
pairs are retained in each fiber. Size Rankin, Mertens coefficients,
and the local Poisson window are then applied to these concrete sets.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- The pair projection of a finite set with its first coordinate fixed. -/
def fixedFirstPairs (S : Finset (ℕ × (ℕ × ℕ))) (d : ℕ) : Finset (ℕ × ℕ) :=
  (S.filter (fun r => r.1 = d)).image Prod.snd

theorem mem_fixedFirstPairs {S : Finset (ℕ × (ℕ × ℕ))} {d : ℕ} {ab : ℕ × ℕ} :
    ab ∈ fixedFirstPairs S d ↔ (d, ab) ∈ S := by
  constructor
  · intro hab
    obtain ⟨r, hr, hrab⟩ := mem_image.mp hab
    have hr' := mem_filter.mp hr
    have he : r = (d, ab) := Prod.ext hr'.2 hrab
    rw [← he]
    exact hr'.1
  · intro hab
    exact mem_image.mpr ⟨(d, ab), mem_filter.mpr ⟨hab, rfl⟩, rfl⟩

/-- The pair projection is injective on the fixed-divisor fiber. -/
theorem sum_fixedFirstPairs (S : Finset (ℕ × (ℕ × ℕ))) (d : ℕ)
    (F : ℕ × ℕ → ℝ) :
    (∑ r ∈ S.filter (fun r => r.1 = d), F r.2) =
      ∑ ab ∈ fixedFirstPairs S d, F ab := by
  unfold fixedFirstPairs
  symm
  apply sum_image
  intro r hr s hs hrs
  exact Prod.ext ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm) hrs

/-- Exact regrouping of the reduced witnesses over all divisors of the gap. -/
theorem sum_reducedBand_by_divisors (x y T c : ℝ) (k : ℕ) (left : Bool)
    (hk : k ≠ 0) (W : ℕ → ℕ → ℕ → ℝ) :
    (∑ r ∈ reducedBandWitnesses x y T c k left, W r.1 r.2.1 r.2.2) =
      ∑ d ∈ k.divisors, ∑ ab ∈ fixedFirstPairs (reducedBandWitnesses x y T c k left) d,
        W d ab.1 ab.2 := by
  let S := reducedBandWitnesses x y T c k left
  have hmap : ∀ r ∈ S, r.1 ∈ k.divisors := by
    intro r hr
    have hprops := reducedBandWitnesses_properties hr
    exact Nat.mem_divisors.mpr ⟨hprops.2.2.2.1, hk⟩
  calc
    _ = ∑ d ∈ k.divisors, ∑ r ∈ S.filter (fun r => r.1 = d), W r.1 r.2.1 r.2.2 :=
      (sum_fiberwise_of_maps_to hmap (fun r => W r.1 r.2.1 r.2.2)).symm
    _ = ∑ d ∈ k.divisors, ∑ r ∈ S.filter (fun r => r.1 = d), W d r.2.1 r.2.2 := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro r hr
      rw [(mem_filter.mp hr).2]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      exact sum_fixedFirstPairs S d (fun ab => W d ab.1 ab.2)

/-- The actual reduced left band pairs lie in the two required smooth-number
boxes and satisfy exactly the local window. -/
theorem reduced_left_pair_conditions {x y T c : ℝ} {k d : ℕ} {ab : ℕ × ℕ}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hab : ab ∈ fixedFirstPairs (reducedBandWitnesses x y T c k true) d) :
    ab.1 ∈ smoothNumbers ⌊x ^ (1 / 3 : ℝ)⌋₊ (⌊y ^ 3⌋₊).primesLE ∧
    ab.2 ∈ smoothNumbers ⌊x ^ (1 / 3 : ℝ)⌋₊ (⌊x ^ (1 / 3 : ℝ)⌋₊).primesLE ∧
      |((omegaOutside d.primeFactors ab.2 : ℝ) -
        omegaOutside d.primeFactors ab.1) - (-c)| ≤ T := by
  have hr := mem_fixedFirstPairs.mp hab
  obtain ⟨hd, hA, hB, _hdk, hpair⟩ := reducedBandWitnesses_properties hr
  obtain ⟨_ha, _hb, haX, hbX⟩ := bandPairs_bounds hpair
  have hleft : x ^ (1 / 3 : ℝ) / y ^ 3 < ((d * ab.1 : ℕ) : ℝ) ∧
      smoothAt (y ^ 3) (d * ab.1) ∧ smoothAt (x ^ (1 / 3 : ℝ)) (d * ab.2) :=
    (mem_filter.mp hpair).2.1
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt hd
  have hAle : ab.1 ≤ d * ab.1 := by
    simpa only [one_mul] using Nat.mul_le_mul_right ab.1 hd1
  have hBle : ab.2 ≤ d * ab.2 := by
    simpa only [one_mul] using Nat.mul_le_mul_right ab.2 hd1
  have hAN : ab.1 ≤ ⌊x ^ (1 / 3 : ℝ)⌋₊ :=
    Nat.le_floor ((Nat.cast_le.mpr hAle).trans haX)
  have hBN : ab.2 ≤ ⌊x ^ (1 / 3 : ℝ)⌋₊ :=
    Nat.le_floor ((Nat.cast_le.mpr hBle).trans hbX)
  refine ⟨?_, ?_, ?_⟩
  · apply mem_smoothNumbers_of_bound (pow_nonneg hy 3) (Nat.succ_le_of_lt hA) hAN
    intro p hp
    exact hleft.2.1 p (Nat.prime_of_mem_primeFactors hp)
      (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) d)
  · apply mem_smoothNumbers_of_bound (Real.rpow_nonneg hx.le _)
      (Nat.succ_le_of_lt hB) hBN
    intro p hp
    exact hleft.2.2 p (Nat.prime_of_mem_primeFactors hp)
      (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) d)
  · have hh := reducedBandWitnesses_omega_window hr
    simpa only [sub_neg_eq_add] using hh

/-- The existing Rankin theorem holds pointwise on every actual left divisor fiber. -/
theorem reduced_left_pair_rankin {x y T c : ℝ} {k d : ℕ} {ab : ℕ × ℕ}
    (hx : 0 < x) (hy : 1 < y) (hk : 0 < k)
    (hkX : (k : ℝ) ≤ x ^ (1 / 6 : ℝ))
    (hab : ab ∈ fixedFirstPairs (reducedBandWitnesses x y T c k true) d) :
    epsTotientWeight ab.1 ≤ Real.exp (1 / 2 - (Real.log x / Real.log y) / 36) *
      tiltedTotientWeight (1 / (2 * Real.log (y ^ 3))) ab.1 := by
  have hr := mem_fixedFirstPairs.mp hab
  obtain ⟨hd, hA, _hB, hdk, hpair⟩ := reducedBandWitnesses_properties hr
  have hleft : x ^ (1 / 3 : ℝ) / y ^ 3 < ((d * ab.1 : ℕ) : ℝ) ∧
      smoothAt (y ^ 3) (d * ab.1) ∧ smoothAt (x ^ (1 / 3 : ℝ)) (d * ab.2) :=
    (mem_filter.mp hpair).2.1
  have hdX : (d : ℝ) ≤ x ^ (1 / 6 : ℝ) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hk hdk)).trans hkX
  exact smooth_factor_rankin_nat hx hy hd.ne' hA.ne' hdX
    (by simpa only [Nat.cast_mul] using hleft.1)

/-- Summed size Rankin on the same finite pair set. -/
theorem reduced_left_pair_sum_rankin {x y T c : ℝ} {k d : ℕ}
    (hx : 0 < x) (hy : 1 < y) (hk : 0 < k)
    (hkX : (k : ℝ) ≤ x ^ (1 / 6 : ℝ)) :
    (∑ ab ∈ fixedFirstPairs (reducedBandWitnesses x y T c k true) d,
      epsTotientWeight ab.1 * epsTotientWeight ab.2) ≤
      Real.exp (1 / 2 - (Real.log x / Real.log y) / 36) *
        ∑ ab ∈ fixedFirstPairs (reducedBandWitnesses x y T c k true) d,
          tiltedTotientWeight (1 / (2 * Real.log (y ^ 3))) ab.1 * epsTotientWeight ab.2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro ab hab
  have hh := mul_le_mul_of_nonneg_right
    (reduced_left_pair_rankin hx hy hk hkX hab) (epsTotientWeight_nonneg ab.2)
  simpa only [mul_assoc] using hh

/-- The complete finite coefficient connection for the left orientation.
The constant comes from Mertens. The theorem assumes neither a band
Gaussian bound nor a Rankin comparison: both are established and
inserted on the actual reduced witness sets. -/
theorem exists_left_band_weight_gaussian :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ x : ℝ, 512 ≤ x → 1 ≤ Real.log (Real.log x) →
      ∀ y : ℝ, 2 ≤ y → y ^ 3 ≤ x → ∀ T c : ℝ, 0 ≤ T →
        |c| ≤ 100 * (Real.log (Real.log x) + C₀) →
      ∀ k : ℕ, 0 < k → (k : ℝ) ≤ x ^ (1 / 6 : ℝ) →
      (∑ ab ∈ compatibleBandPairs x y T c k true,
        (Nat.gcd ab.1 ab.2 : ℝ) * epsTotientWeight ab.1 * epsTotientWeight ab.2) ≤
        (Real.exp (1 / 2 - (Real.log x / Real.log y) / 36) *
          (2 * (2 * T + 1) / Real.sqrt (Real.log (Real.log x) + C₀)) *
          Real.exp (2 * (Real.log (Real.log x) + C₀) -
            c ^ 2 / (20000 * (Real.log (Real.log x) + C₀)) + T / 144)) *
          primeRatio k ^ 32 := by
  obtain ⟨C₀, hC₀, hGauss⟩ := exists_natPair_window_gaussian
  refine ⟨C₀, hC₀, ?_⟩
  intro x hx hlam y hy hycube T c hT hc k hk hkX
  let Q : ℝ := Real.log (Real.log x) + C₀
  let R : ℝ := Real.exp (1 / 2 - (Real.log x / Real.log y) / 36)
  let G : ℝ := R * (2 * (2 * T + 1) / Real.sqrt Q) *
    Real.exp (2 * Q - c ^ 2 / (20000 * Q) + T / 144)
  let S := reducedBandWitnesses x y T c k true
  let E : ℕ → Finset (ℕ × ℕ) := fun d => fixedFirstPairs S d
  let N : ℕ := ⌊x ^ (1 / 3 : ℝ)⌋₊
  have hx0 : 0 < x := by linarith
  have hy1 : 1 < y := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hv8 : 8 ≤ y ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy 3
    norm_num at hh ⊢
    exact hh
  have hQ : 2 ≤ Q := by dsimp [Q]; linarith
  have hG0 : 0 ≤ G := by dsimp [G, R]; positivity
  have hpair (d : ℕ) :
      (∑ ab ∈ E d, epsTotientWeight ab.1 * epsTotientWeight ab.2) ≤
        R * ((2 * primeRatio d ^ 27 * (2 * T + 1) / Real.sqrt Q) *
          Real.exp (2 * Q - c ^ 2 / (20000 * Q) + T / 144)) := by
    have hmem : ∀ ab ∈ E d,
        ab.1 ∈ smoothNumbers N (⌊y ^ 3⌋₊).primesLE ∧
        ab.2 ∈ smoothNumbers N (⌊x ^ (1 / 3 : ℝ)⌋₊).primesLE ∧
        |((omegaOutside d.primeFactors ab.2 : ℝ) -
          omegaOutside d.primeFactors ab.1) - (-c)| ≤ T := by
      intro ab hab
      exact reduced_left_pair_conditions hx0 hy0 hab
    have hlocal := hGauss x hx hlam (y ^ 3) hv8 hycube N N d (E d) (-c) T hT
      (by simpa only [abs_neg] using hc) hmem
    have hlocal' :
        (∑ ab ∈ E d,
          tiltedTotientWeight (1 / (2 * Real.log (y ^ 3))) ab.1 * epsTotientWeight ab.2) ≤
          (2 * primeRatio d ^ 27 * (2 * T + 1) / Real.sqrt Q) *
            Real.exp (2 * Q - c ^ 2 / (20000 * Q) + T / 144) := by
      simpa only [neg_sq] using hlocal
    exact (reduced_left_pair_sum_rankin hx0 hy1 hk hkX).trans
      (mul_le_mul_of_nonneg_left hlocal' (Real.exp_pos _).le)
  calc
    _ ≤ ∑ r ∈ S,
        (primeRatio r.1 ^ 4 / (r.1 : ℝ)) *
          epsTotientWeight r.2.1 * epsTotientWeight r.2.2 :=
      band_weight_sum_le_reduced x y T c k true
    _ = ∑ d ∈ k.divisors, (primeRatio d ^ 4 / (d : ℝ)) *
        ∑ ab ∈ E d, epsTotientWeight ab.1 * epsTotientWeight ab.2 := by
      rw [sum_reducedBand_by_divisors x y T c k true hk.ne'
        (fun d A B => (primeRatio d ^ 4 / (d : ℝ)) * epsTotientWeight A * epsTotientWeight B)]
      apply sum_congr rfl
      intro d hd
      rw [mul_sum]
      apply sum_congr rfl
      intro ab hab
      ring
    _ ≤ ∑ d ∈ k.divisors, (primeRatio d ^ 4 / (d : ℝ)) *
        (R * ((2 * primeRatio d ^ 27 * (2 * T + 1) / Real.sqrt Q) *
          Real.exp (2 * Q - c ^ 2 / (20000 * Q) + T / 144))) := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left (hpair d)
        (div_nonneg (pow_nonneg (primeRatio_nonneg d) _) (Nat.cast_nonneg d))
    _ = G * (∑ d ∈ k.divisors, primeRatio d ^ 31 / (d : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      dsimp [G]
      ring
    _ ≤ G * primeRatio k ^ 32 :=
      mul_le_mul_of_nonneg_left (divisor_primeRatio_pow_sum_le 31 hk.ne') hG0

#check @LambertDigits.Pairs.EqualValues.exists_left_band_weight_gaussian
#print axioms exists_left_band_weight_gaussian

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.BandSymmetry
-/

/-!
# Both orientations of the actual band witnesses

Swapping a pair affects only the finite set of smooth kernels.
It swaps the orientation and negates the center of the local omega
window. The common divisor and symmetric weight remain unchanged.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- Swapped kernels have exactly the negated local window. -/
theorem bandPairCondition_swap (x y T c : ℝ) (a b : ℕ) :
    bandPairCondition x y T c false a b ↔
      bandPairCondition x y T (-c) true b a := by
  have hwindow :
      |(LambertDigits.Arithmetic.Model.omega b : ℝ) - LambertDigits.Arithmetic.Model.omega a + c| =
        |(LambertDigits.Arithmetic.Model.omega a : ℝ) - LambertDigits.Arithmetic.Model.omega b + (-c)| := by
    have he : (LambertDigits.Arithmetic.Model.omega b : ℝ) - LambertDigits.Arithmetic.Model.omega a + c =
        -((LambertDigits.Arithmetic.Model.omega a : ℝ) - LambertDigits.Arithmetic.Model.omega b + (-c)) := by ring
    rw [he, abs_neg]
  change
    ((x ^ (1 / 3 : ℝ) / y ^ 3 < (b : ℝ) ∧
        smoothAt (y ^ 3) b ∧ smoothAt (x ^ (1 / 3 : ℝ)) a) ∧
      |(LambertDigits.Arithmetic.Model.omega b : ℝ) - LambertDigits.Arithmetic.Model.omega a + c| ≤ T) ↔
    ((x ^ (1 / 3 : ℝ) / y ^ 3 < (b : ℝ) ∧
        smoothAt (y ^ 3) b ∧ smoothAt (x ^ (1 / 3 : ℝ)) a) ∧
      |(LambertDigits.Arithmetic.Model.omega a : ℝ) - LambertDigits.Arithmetic.Model.omega b + (-c)| ≤ T)
  rw [hwindow]

/-- Swapping the pair also preserves the common-divisor condition. -/
theorem mem_compatibleBandPairs_swap {x y T c : ℝ} {k : ℕ} {ab : ℕ × ℕ} :
    ab ∈ compatibleBandPairs x y T c k false ↔
      ab.swap ∈ compatibleBandPairs x y T (-c) k true := by
  constructor
  · intro hab
    obtain ⟨hpair, hgcd⟩ := mem_filter.mp hab
    obtain ⟨hbox, hcondition⟩ := mem_filter.mp hpair
    have hbounds := mem_product.mp hbox
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hbounds.2, hbounds.1⟩,
      (bandPairCondition_swap x y T c ab.1 ab.2).mp hcondition⟩, ?_⟩
    change Nat.gcd ab.2 ab.1 ∣ k
    simpa only [Nat.gcd_comm] using hgcd
  · intro hab
    obtain ⟨hpair, hgcd⟩ := mem_filter.mp hab
    obtain ⟨hbox, hcondition⟩ := mem_filter.mp hpair
    have hbounds := mem_product.mp hbox
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hbounds.2, hbounds.1⟩,
      (bandPairCondition_swap x y T c ab.1 ab.2).mpr hcondition⟩, ?_⟩
    change Nat.gcd ab.1 ab.2 ∣ k
    change Nat.gcd ab.2 ab.1 ∣ k at hgcd
    simpa only [Nat.gcd_comm] using hgcd

/-- Exact equality of the weighted right and swapped left band pairs. -/
theorem band_weight_sum_swap (x y T c : ℝ) (k : ℕ) :
    (∑ ab ∈ compatibleBandPairs x y T c k false,
      (Nat.gcd ab.1 ab.2 : ℝ) * epsTotientWeight ab.1 * epsTotientWeight ab.2) =
    ∑ ab ∈ compatibleBandPairs x y T (-c) k true,
      (Nat.gcd ab.1 ab.2 : ℝ) * epsTotientWeight ab.1 * epsTotientWeight ab.2 := by
  refine sum_bij (fun ab _ => ab.swap) ?_ ?_ ?_ ?_
  · intro ab hab
    exact mem_compatibleBandPairs_swap.mp hab
  · intro ab hab cd hcd he
    exact Prod.swap_injective he
  · intro cd hcd
    have hmem : cd.swap ∈ compatibleBandPairs x y T c k false :=
      mem_compatibleBandPairs_swap.mpr (by simpa only [Prod.swap_swap] using hcd)
    exact ⟨cd.swap, hmem, Prod.swap_swap cd⟩
  · intro ab hab
    change (Nat.gcd ab.1 ab.2 : ℝ) * epsTotientWeight ab.1 * epsTotientWeight ab.2 =
      (Nat.gcd ab.2 ab.1 : ℝ) * epsTotientWeight ab.2 * epsTotientWeight ab.1
    rw [Nat.gcd_comm ab.1 ab.2]
    ring

/-- A common Mertens constant and weighted local Gaussian majorant
for both orientations and every real window center. -/
theorem exists_band_weight_gaussian :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ x : ℝ, 512 ≤ x → 1 ≤ Real.log (Real.log x) →
      ∀ y : ℝ, 2 ≤ y → y ^ 3 ≤ x → ∀ T c : ℝ, 0 ≤ T →
        |c| ≤ 100 * (Real.log (Real.log x) + C₀) →
      ∀ k : ℕ, 0 < k → (k : ℝ) ≤ x ^ (1 / 6 : ℝ) → ∀ left : Bool,
      (∑ ab ∈ compatibleBandPairs x y T c k left,
        (Nat.gcd ab.1 ab.2 : ℝ) * epsTotientWeight ab.1 * epsTotientWeight ab.2) ≤
        (Real.exp (1 / 2 - (Real.log x / Real.log y) / 36) *
          (2 * (2 * T + 1) / Real.sqrt (Real.log (Real.log x) + C₀)) *
          Real.exp (2 * (Real.log (Real.log x) + C₀) -
            c ^ 2 / (20000 * (Real.log (Real.log x) + C₀)) + T / 144)) *
          primeRatio k ^ 32 := by
  obtain ⟨C₀, hC₀, hleft⟩ := exists_left_band_weight_gaussian
  refine ⟨C₀, hC₀, ?_⟩
  intro x hx hlam y hy hycube T c hT hc k hk hkX left
  cases left with
  | false =>
      rw [band_weight_sum_swap]
      have hh := hleft x hx hlam y hy hycube T (-c) hT
        (by simpa only [abs_neg] using hc) k hk hkX
      simpa only [neg_sq] using hh
  | true => exact hleft x hx hlam y hy hycube T c hT hc k hk hkX

#check @LambertDigits.Pairs.EqualValues.exists_band_weight_gaussian
#print axioms exists_band_weight_gaussian

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.Bands
-/

/-!
# A uniform finite sum of triadic band weights

The fourth positive term of the exponential series gives directly
`T^3 exp(-T/48) ≤ 24*48^4/T`. For `T=3^j`, a finite geometric sum
therefore suffices. One additional terminal band with arbitrary
`T≥1` is covered by the same fixed constant.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Pairs.EqualValues

def bandWeight (T : ℝ) : ℝ := T ^ 3 * Real.exp (-(T / 48))

theorem bandWeight_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ bandWeight T := by
  unfold bandWeight
  positivity

/-- A single power term of the exponential series suffices for summability. -/
theorem bandWeight_le_inv {T : ℝ} (hT : 0 < T) :
    bandWeight T ≤ (24 * (48 : ℝ) ^ 4) / T := by
  have he := Real.pow_div_factorial_le_exp (T / 48) (by positivity) 4
  norm_num [Nat.factorial] at he
  have hpow : T ^ 4 ≤ (24 * (48 : ℝ) ^ 4) * Real.exp (T / 48) := by
    nlinarith [he]
  have hm : T ^ 4 * Real.exp (-(T / 48)) ≤ 24 * (48 : ℝ) ^ 4 := by
    have hh := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-(T / 48))).le
    simpa only [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] using hh
  apply (le_div_iff₀ hT).mpr
  calc
    bandWeight T * T = T ^ 4 * Real.exp (-(T / 48)) := by unfold bandWeight; ring
    _ ≤ 24 * (48 : ℝ) ^ 4 := hm

theorem geometric_third_sum_le (J : ℕ) :
    (∑ j ∈ range J, (1 / 3 : ℝ) ^ j) ≤ 3 / 2 := by
  have hg := geom_sum_mul_neg (1 / 3 : ℝ) J
  have hp : 0 ≤ (1 / 3 : ℝ) ^ J := by positivity
  linarith

/-- Every finite number of triadic bands has the same fixed bound. -/
theorem triadic_band_sum_le (J : ℕ) :
    (∑ j ∈ range J, bandWeight ((3 : ℝ) ^ j)) ≤ 36 * (48 : ℝ) ^ 4 := by
  have hterm (j : ℕ) :
      bandWeight ((3 : ℝ) ^ j) ≤ (24 * (48 : ℝ) ^ 4) * (1 / 3 : ℝ) ^ j := by
    calc
      _ ≤ (24 * (48 : ℝ) ^ 4) / ((3 : ℝ) ^ j) := bandWeight_le_inv (by positivity)
      _ = _ := by rw [div_pow, one_pow]; ring
  calc
    (∑ j ∈ range J, bandWeight ((3 : ℝ) ^ j)) ≤
        ∑ j ∈ range J, (24 * (48 : ℝ) ^ 4) * (1 / 3 : ℝ) ^ j :=
      sum_le_sum (fun j _ => hterm j)
    _ = (24 * (48 : ℝ) ^ 4) * (∑ j ∈ range J, (1 / 3 : ℝ) ^ j) := by rw [mul_sum]
    _ ≤ (24 * (48 : ℝ) ^ 4) * (3 / 2) :=
      mul_le_mul_of_nonneg_left (geometric_third_sum_le J) (by positivity)
    _ = 36 * (48 : ℝ) ^ 4 := by ring

theorem bandWeight_le_const {T : ℝ} (hT : 1 ≤ T) :
    bandWeight T ≤ 24 * (48 : ℝ) ^ 4 := by
  have hT0 : 0 < T := by linarith
  apply (bandWeight_le_inv hT0).trans
  apply (div_le_iff₀ hT0).mpr
  nlinarith

/-- An arbitrary additional terminal band `T≥1` is explicitly included. -/
theorem triadic_band_sum_with_end_le (J : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    (∑ j ∈ range J, bandWeight ((3 : ℝ) ^ j)) + bandWeight T ≤
      60 * (48 : ℝ) ^ 4 := by
  have hmain := triadic_band_sum_le J
  have hend := bandWeight_le_const hT
  linarith

#check @LambertDigits.Pairs.EqualValues.triadic_band_sum_with_end_le
#print axioms triadic_band_sum_with_end_le

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.SourceThresholds
-/

/-! # Common thresholds for the smooth sources and the size tilt -/
noncomputable section
open scoped BigOperators Classical
namespace LambertDigits.Pairs.EqualValues

def epsArithmeticThreshold (C₀ : ℝ) : ℝ :=
  max (Real.exp (Real.exp 1152)) (Real.exp (Real.exp C₀))

theorem log_large_of_eps_threshold {x : ℝ}
    (hx : Real.exp (Real.exp 1152) ≤ x) : 7200 ≤ Real.log x := by
  have hh := Real.log_le_log (Real.exp_pos (Real.exp 1152)) hx
  rw [Real.log_exp] at hh
  have he := Real.pow_div_factorial_le_exp (1152 : ℝ) (by norm_num) 2
  norm_num [Nat.factorial] at he
  linarith

/-- Exactly the comparison with x^(1/6) needed in the Rankin step. -/
theorem hundred_loglog_le_sixth_rpow {x : ℝ}
    (hx : Real.exp (Real.exp 1152) ≤ x) :
    100 * Real.log (Real.log x) ≤ x ^ (1 / 6 : ℝ) := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hL := log_large_of_eps_threshold hx
  have hL0 : 0 < Real.log x := by linarith
  have hlam := Real.log_le_sub_one_of_pos hL0
  have he := Real.pow_div_factorial_le_exp (Real.log x / 6)
    (by positivity : 0 ≤ Real.log x / 6) 2
  norm_num [Nat.factorial] at he
  have hm : 0 ≤ Real.log x * (Real.log x - 7200) :=
    mul_nonneg hL0.le (sub_nonneg.mpr hL)
  have hid : Real.exp (Real.log x / 6) = x ^ (1 / 6 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    ring
  rw [hid] at he
  nlinarith

/-- All size conditions hold simultaneously for every real x
above the single stated threshold. -/
theorem sources_thresholds {C₀ x : ℝ} (hC : 1 ≤ C₀)
    (hx : epsArithmeticThreshold C₀ ≤ x) :
    512 ≤ x ∧ 1 < x ∧ 1 ≤ Real.log (Real.log x) ∧
    C₀ ≤ Real.log (Real.log x) ∧
    2 ≤ Real.log (Real.log x) + C₀ ∧
    Real.log (Real.log x) + C₀ ≤ 2 * Real.log (Real.log x) ∧
    100 * Real.log (Real.log x) ≤ x ^ (1 / 6 : ℝ) ∧
    100 * Real.log (Real.log x) ≤ Real.sqrt x ∧
    x ^ (1 / 3 : ℝ) < Real.sqrt x := by
  have hxS : Real.exp (Real.exp 1152) ≤ x := (le_max_left _ _).trans hx
  have hxC : Real.exp (Real.exp C₀) ≤ x := (le_max_right _ _).trans hx
  have hs := analytic_thresholds hxS
  have hx0 : 0 < x := zero_lt_one.trans hs.1
  have hL := log_large_of_eps_threshold hxS
  have hlog := Real.log_le_log (Real.exp_pos (Real.exp C₀)) hxC
  rw [Real.log_exp] at hlog
  have hlamC := Real.log_le_log (Real.exp_pos C₀) hlog
  rw [Real.log_exp] at hlamC
  have hex := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx0] at hex
  have hx512 : 512 ≤ x := by linarith
  have hlow := hundred_loglog_le_sixth_rpow hxS
  have hhigh : x ^ (1 / 6 : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hs.1.le (by norm_num)
  have hroot : x ^ (1 / 3 : ℝ) < Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hs.1 (by norm_num)
  refine ⟨hx512, hs.1, hs.2.2.1, hlamC, ?_, ?_, hlow, hlow.trans hhigh, hroot⟩
  · linarith [hs.2.2.1]
  · linarith

#check @LambertDigits.Pairs.EqualValues.sources_thresholds
#print axioms sources_thresholds
end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.BandScalar
-/

/-! # Explicit scalar constants in the local band argument -/
noncomputable section
open scoped BigOperators Classical
namespace LambertDigits.Pairs.EqualValues

theorem band_scalar_le {x y C₀ k : ℝ}
    (hx : 1 < x) (hy : 1 < y) (hlam : 1 ≤ Real.log (Real.log x))
    (hC : 0 ≤ C₀) (hClam : C₀ ≤ Real.log (Real.log x))
    (hT : 1 ≤ Real.log x / Real.log y) :
    (Real.exp (1 / 2 - (Real.log x / Real.log y) / 36) *
        (2 * (2 * (Real.log x / Real.log y) + 1) /
          Real.sqrt (Real.log (Real.log x) + C₀)) *
        Real.exp (2 * (Real.log (Real.log x) + C₀) -
          k ^ 2 / (20000 * (Real.log (Real.log x) + C₀)) +
          (Real.log x / Real.log y) / 144)) / (Real.log y) ^ 2 ≤
      6 * Real.exp (1 / 2 + 2 * C₀) *
        (Real.exp (-((1 / 40000 : ℝ) * k ^ 2 / Real.log (Real.log x))) /
          Real.sqrt (Real.log (Real.log x))) * bandWeight (Real.log x / Real.log y) := by
  let L := Real.log x
  let lam := Real.log (Real.log x)
  let Q := lam + C₀
  let T := Real.log x / Real.log y
  have hL : 0 < L := Real.log_pos hx
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hlam0 : 0 < lam := by dsimp [lam]; linarith
  have hQ0 : 0 < Q := by dsimp [Q]; linarith
  have hlamQ : lam ≤ Q := by dsimp [Q]; linarith
  have hQlam : Q ≤ 2 * lam := by dsimp [Q, lam]; linarith
  have hT1 : 1 ≤ T := hT
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ0
  have hslam : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam0
  have hs : Real.sqrt lam ≤ Real.sqrt Q := Real.sqrt_le_sqrt hlamQ
  have hgauss : Real.exp (-k ^ 2 / (20000 * Q)) / Real.sqrt Q ≤
      Real.exp (-((1 / 40000 : ℝ) * k ^ 2 / lam)) / Real.sqrt lam := by
    have hd := div_le_div_of_nonneg_left (sq_nonneg k)
      (by positivity : 0 < 20000 * Q) (show 20000 * Q ≤ 40000 * lam by linarith)
    have he : -k ^ 2 / (20000 * Q) ≤ -((1 / 40000 : ℝ) * k ^ 2 / lam) := by
      have heq : (1 / 40000 : ℝ) * k ^ 2 / lam = k ^ 2 / (40000 * lam) := by ring
      rw [heq]
      simpa only [neg_div] using (neg_le_neg hd)
    calc
      _ ≤ Real.exp (-((1 / 40000 : ℝ) * k ^ 2 / lam)) / Real.sqrt Q :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) hsQ.le
      _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le hslam hs
  have hexpL : Real.exp (2 * lam) = L ^ 2 := by
    rw [show 2 * lam = lam + lam by ring, Real.exp_add]
    dsimp [lam, L]
    rw [Real.exp_log (Real.log_pos hx)]
    ring
  have hexp : Real.exp (1 / 2 - T / 36) *
      Real.exp (2 * Q - k ^ 2 / (20000 * Q) + T / 144) =
      Real.exp (1 / 2 + 2 * C₀) * L ^ 2 *
        Real.exp (-k ^ 2 / (20000 * Q)) * Real.exp (-T / 48) := by
    rw [← hexpL]
    repeat rw [← Real.exp_add]
    congr 1
    dsimp [Q]
    ring
  have hpoly : 2 * (2 * T + 1) * T ^ 2 ≤ 6 * T ^ 3 := by
    have hh := mul_nonneg (sub_nonneg.mpr hT1) (sq_nonneg T)
    nlinarith
  change (Real.exp (1 / 2 - T / 36) * (2 * (2 * T + 1) / Real.sqrt Q) *
    Real.exp (2 * Q - k ^ 2 / (20000 * Q) + T / 144)) / (Real.log y) ^ 2 ≤
      6 * Real.exp (1 / 2 + 2 * C₀) *
      (Real.exp (-((1 / 40000 : ℝ) * k ^ 2 / lam)) / Real.sqrt lam) * bandWeight T
  calc
    _ = (2 * (2 * T + 1) / Real.sqrt Q) *
        ((Real.exp (1 / 2 - T / 36) *
          Real.exp (2 * Q - k ^ 2 / (20000 * Q) + T / 144)) / (Real.log y) ^ 2) := by ring
    _ = (2 * (2 * T + 1) / Real.sqrt Q) *
        ((Real.exp (1 / 2 + 2 * C₀) * L ^ 2 *
          Real.exp (-k ^ 2 / (20000 * Q)) * Real.exp (-T / 48)) / (Real.log y) ^ 2) := by rw [hexp]
    _ = (2 * (2 * T + 1) * T ^ 2) * Real.exp (1 / 2 + 2 * C₀) *
        (Real.exp (-k ^ 2 / (20000 * Q)) / Real.sqrt Q) * Real.exp (-T / 48) := by
      dsimp [T, L]
      field_simp [hlogy.ne', hsQ.ne'] <;> ring
    _ ≤ (6 * T ^ 3) * Real.exp (1 / 2 + 2 * C₀) *
        (Real.exp (-k ^ 2 / (20000 * Q)) / Real.sqrt Q) * Real.exp (-T / 48) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le)
        (div_nonneg (Real.exp_pos _).le hsQ.le)) (Real.exp_pos _).le
    _ ≤ (6 * T ^ 3) * Real.exp (1 / 2 + 2 * C₀) *
        (Real.exp (-((1 / 40000 : ℝ) * k ^ 2 / lam)) / Real.sqrt lam) * Real.exp (-T / 48) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgauss (by positivity)) (Real.exp_pos _).le
    _ = _ := by unfold bandWeight; ring

#check @LambertDigits.Pairs.EqualValues.band_scalar_le
#print axioms band_scalar_le
end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.BandGaussian
-/

/-! # Gaussian bound for an actual roughness band, in both orientations -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Pairs.EqualValues

def epsBandConstant (C₀ : ℝ) : ℝ :=
  6 * roughSieveConstant * Real.exp (1 / 2 + 2 * C₀)

theorem epsBandConstant_pos (C₀ : ℝ) : 0 < epsBandConstant C₀ := by
  unfold epsBandConstant
  exact mul_pos (mul_pos (by norm_num) roughSieveConstant_pos) (Real.exp_pos _)

/-- No local number-theoretic theorem remains in the assumptions: the sieve,
coefficients, Poisson window, Rankin, and divisor weight are all supplied. -/
theorem exists_bandSources_gaussian :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ height : ℕ → ℕ, ∀ x : ℝ,
      max roughSieveThreshold (epsArithmeticThreshold C₀) ≤ x →
      ∀ k : ℕ, 0 < k → (k : ℝ) ≤ 100 * Real.log (Real.log x) →
      ∀ y : ℝ, 2 ≤ y → y ≤ x ^ (1 / 3 : ℝ) → y ^ 3 ≤ x →
      1 ≤ Real.log x / Real.log y →
      ∀ c : ℝ, |c| = (k : ℝ) → ∀ left : Bool,
      ((bandSources height x y (Real.log x / Real.log y) c k left).card : ℝ) ≤
        epsBandConstant C₀ * x * primeRatio k ^ 34 *
          (Real.exp (-((1 / 40000 : ℝ) * (k : ℝ) ^ 2 / Real.log (Real.log x))) /
            Real.sqrt (Real.log (Real.log x))) * bandWeight (Real.log x / Real.log y) := by
  obtain ⟨C₀, hC₀, hweight⟩ := exists_band_weight_gaussian
  refine ⟨C₀, hC₀, ?_⟩
  intro height x hx k hk hklam y hy hyX hycube hT c hc left
  have hxS : roughSieveThreshold ≤ x := (le_max_left _ _).trans hx
  have hxA : epsArithmeticThreshold C₀ ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hx512, hx1, hlam, hClam, hQ2, hQlam, hsmall, hsqrt, hroot⟩ := sources_thresholds hC₀ hxA
  have hx0 : 0 ≤ x := by linarith
  have hy1 : 1 < y := by linarith
  have hkX : (k : ℝ) ≤ x ^ (1 / 6 : ℝ) := hklam.trans hsmall
  have hcbound : |c| ≤ 100 * (Real.log (Real.log x) + C₀) := by rw [hc]; linarith
  have hcsq : c ^ 2 = (k : ℝ) ^ 2 := by rw [← hc, sq_abs]
  have hw := hweight x hx512 hlam y hy hycube (Real.log x / Real.log y) c
    (zero_le_one.trans hT) hcbound k hk hkX left
  have hs := bandSources_weighted_bound height x y (Real.log x / Real.log y) c k left
    hxS hy hyX hk
  have hpref : 0 ≤ roughSieveConstant * x * primeRatio k ^ 2 / (Real.log y) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg roughSieveConstant_pos.le hx0) (sq_nonneg _))
      (sq_nonneg _)
  have hraw := hs.trans (mul_le_mul_of_nonneg_left hw hpref)
  have hscalar := band_scalar_le (k := c) hx1 hy1 hlam (zero_le_one.trans hC₀) hClam hT
  rw [hcsq] at hscalar
  let G := Real.exp (-((1 / 40000 : ℝ) * (k : ℝ) ^ 2 / Real.log (Real.log x))) /
    Real.sqrt (Real.log (Real.log x))
  let U := Real.exp (1 / 2 - (Real.log x / Real.log y) / 36) *
    (2 * (2 * (Real.log x / Real.log y) + 1) / Real.sqrt (Real.log (Real.log x) + C₀)) *
    Real.exp (2 * (Real.log (Real.log x) + C₀) -
      (k : ℝ) ^ 2 / (20000 * (Real.log (Real.log x) + C₀)) + (Real.log x / Real.log y) / 144)
  rw [hcsq] at hraw
  change _ ≤ (roughSieveConstant * x * primeRatio k ^ 2 / (Real.log y) ^ 2) *
    (U * primeRatio k ^ 32) at hraw
  change U / (Real.log y) ^ 2 ≤ 6 * Real.exp (1 / 2 + 2 * C₀) * G *
    bandWeight (Real.log x / Real.log y) at hscalar
  have hmult := mul_le_mul_of_nonneg_left hscalar
    (mul_nonneg (mul_nonneg roughSieveConstant_pos.le hx0)
      (pow_nonneg (primeRatio_nonneg k) 34))
  calc
    _ ≤ (roughSieveConstant * x * primeRatio k ^ 2 / (Real.log y) ^ 2) *
        (U * primeRatio k ^ 32) := hraw
    _ = (roughSieveConstant * x * primeRatio k ^ 34) * (U / (Real.log y) ^ 2) := by ring
    _ ≤ (roughSieveConstant * x * primeRatio k ^ 34) *
        (6 * Real.exp (1 / 2 + 2 * C₀) * G * bandWeight (Real.log x / Real.log y)) := hmult
    _ = _ := by unfold epsBandConstant; dsimp [G]; ring

#check @LambertDigits.Pairs.EqualValues.exists_bandSources_gaussian
#print axioms exists_bandSources_gaussian
end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.BandCover
-/

/-!
# A finite triadic cover of the possible remainder primes

The cover consists of the terminal band [2,8] and finitely many bands
[x^(1/3^j), x^(3/3^j)]. The explicit index bound is intentionally coarse.
No limit or new analytic assumption is used.
-/

noncomputable section

namespace LambertDigits.Pairs.EqualValues

def triadicBandBase (x : ℝ) (j : ℕ) : ℝ := x ^ (1 / (3 : ℝ) ^ j)

def bandIndexBound (x : ℝ) : ℕ := ⌈Real.log x / Real.log 2⌉₊ + 1

theorem natCast_add_one_le_three_pow (n : ℕ) :
    (n : ℝ) + 1 ≤ (3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem triadicBandBase_pos {x : ℝ} (hx : 0 < x) (j : ℕ) :
    0 < triadicBandBase x j :=
  Real.rpow_pos_of_pos hx _

theorem log_triadicBandBase {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Real.log (triadicBandBase x j) = Real.log x / (3 : ℝ) ^ j := by
  rw [triadicBandBase, Real.log_rpow hx]
  ring

/-- The band parameter is exactly the power of three to be summed. -/
theorem triadicBand_parameter {x : ℝ} (hx : 1 < x) (j : ℕ) :
    Real.log x / Real.log (triadicBandBase x j) = (3 : ℝ) ^ j := by
  rw [log_triadicBandBase (zero_lt_one.trans hx)]
  have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have hpow : (3 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [hlog, hpow] <;> ring

theorem triadicBand_parameter_ge_three {x : ℝ} (hx : 1 < x)
    {j : ℕ} (hj : 1 ≤ j) :
    3 ≤ Real.log x / Real.log (triadicBandBase x j) := by
  rw [triadicBand_parameter hx]
  simpa only [pow_one] using
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hj)

/-- The upper band boundary also remains below the source bound x. -/
theorem triadicBandBase_cube_le {x : ℝ} (hx : 1 ≤ x)
    {j : ℕ} (hj : 1 ≤ j) : (triadicBandBase x j) ^ 3 ≤ x := by
  have hthree : (3 : ℝ) ≤ (3 : ℝ) ^ j := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hj)
  have hP : (0 : ℝ) < 3 ^ j := by positivity
  have hexp : (1 / (3 : ℝ) ^ j) * 3 ≤ 1 := by
    have hh : (3 : ℝ) / 3 ^ j ≤ 1 := (div_le_one hP).mpr hthree
    calc
      (1 / (3 : ℝ) ^ j) * 3 = 3 / (3 : ℝ) ^ j := by ring
      _ ≤ 1 := hh
  calc
    (triadicBandBase x j) ^ 3 = x ^ ((1 / (3 : ℝ) ^ j) * (3 : ℝ)) := by
      exact (Real.rpow_mul_natCast (zero_le_one.trans hx) _ 3).symm
    _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hexp
    _ = x := Real.rpow_one x

/-- Every possible smallest remainder prime lies in one of the finitely
many triadic bands or in the single terminal band [2,8]. -/
theorem finite_triadic_band_cover {x p : ℝ}
    (hx : 8 ≤ x) (hp2 : 2 ≤ p) (hpx : p ≤ x) :
    (2 ≤ p ∧ p ≤ 8) ∨
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ bandIndexBound x ∧
        2 ≤ triadicBandBase x j ∧ triadicBandBase x j ≤ p ∧
        p ≤ (triadicBandBase x j) ^ 3 := by
  by_cases hp8 : p ≤ 8
  · exact Or.inl ⟨hp2, hp8⟩
  have hp8' : 8 < p := lt_of_not_ge hp8
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlp : 0 < Real.log p := Real.log_pos hp1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlpx : Real.log p ≤ Real.log x := Real.log_le_log hp0 hpx
  have hl2p : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have ht : 1 ≤ Real.log x / Real.log p := (le_div_iff₀ hlp).mpr (by simpa using hlpx)
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near ht (by norm_num : (1 : ℝ) < 3)
  have hnL : (n : ℝ) ≤ Real.log x / Real.log 2 := by
    have hnP : (n : ℝ) ≤ (3 : ℝ) ^ n := by
      linarith [natCast_add_one_le_three_pow n]
    exact hnP.trans (hnlo.trans (div_le_div_of_nonneg_left hlx.le hl2 hl2p))
  have hnceil : n ≤ ⌈Real.log x / Real.log 2⌉₊ :=
    Nat.cast_le.mp (hnL.trans (Nat.le_ceil _))
  have hjBound : n + 1 ≤ bandIndexBound x := by
    unfold bandIndexBound
    exact Nat.succ_le_succ hnceil
  have hy0 : 0 < triadicBandBase x (n + 1) := triadicBandBase_pos hx0 _
  have hPN : (0 : ℝ) < 3 ^ (n + 1) := by positivity
  have hP : (0 : ℝ) < 3 ^ n := by positivity
  have hupper : Real.log x / (3 : ℝ) ^ (n + 1) ≤ Real.log p := by
    apply (div_le_iff₀ hPN).mpr
    have hh := (div_lt_iff₀ hlp).mp hnhi
    linarith
  have hlower : Real.log p ≤ 3 * (Real.log x / (3 : ℝ) ^ (n + 1)) := by
    have hh : (3 : ℝ) ^ n * Real.log p ≤ Real.log x :=
      (le_div_iff₀ hlp).mp hnlo
    have hdiv : Real.log p ≤ Real.log x / (3 : ℝ) ^ n := by
      apply (le_div_iff₀ hP).mpr
      nlinarith
    have hidentity : Real.log x / (3 : ℝ) ^ n =
        3 * (Real.log x / (3 : ℝ) ^ (n + 1)) := by
      rw [pow_succ]
      field_simp <;> ring
    rw [← hidentity]
    exact hdiv
  have hyp : triadicBandBase x (n + 1) ≤ p := by
    apply (Real.log_le_log_iff hy0 hp0).mp
    simpa only [log_triadicBandBase hx0] using hupper
  have hpy : p ≤ (triadicBandBase x (n + 1)) ^ 3 := by
    apply (Real.log_le_log_iff hp0 (pow_pos hy0 3)).mp
    simpa only [Real.log_pow, Nat.cast_ofNat, log_triadicBandBase hx0] using hlower
  have hy2 : 2 ≤ triadicBandBase x (n + 1) := by
    by_contra hnot
    have hylt : triadicBandBase x (n + 1) < 2 := lt_of_not_ge hnot
    have hh := pow_le_pow_left₀ hy0.le hylt.le 3
    norm_num at hh
    linarith
  exact Or.inr ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), hjBound, hy2, hyp, hpy⟩

#check @LambertDigits.Pairs.EqualValues.finite_triadic_band_cover
#check @LambertDigits.Pairs.EqualValues.triadicBand_parameter
#print axioms finite_triadic_band_cover
#print axioms triadicBand_parameter

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.SmoothRemainder
-/

/-!
# Smooth prefix, rough remainder, and the two collision windows

Every product decomposition is an actual natural-number product.
No coprimality is assumed; corrections to the distinct-prime-factor
count are bounded by the residual factors.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

theorem prime_dvd_prefix_le_next {n r p : ℕ}
    (hr : r < n.primeFactorsList.length) (hp : p.Prime)
    (hdiv : p ∣ prefixFactor n r) : p ≤ n.primeFactorsList[r]'hr := by
  have hprimes : ∀ q ∈ n.primeFactorsList.take r, _root_.Prime q := by
    intro q hq
    exact Nat.prime_iff.mp (Nat.prime_of_mem_primeFactorsList
      ((List.take_sublist r n.primeFactorsList).subset hq))
  have hmem : p ∈ n.primeFactorsList.take r :=
    mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp) hprimes hdiv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hjmin : j < min r n.primeFactorsList.length := by
    simpa only [List.length_take] using hj
  have hjr : j < r := (lt_min_iff.mp hjmin).1
  have hjn : j < n.primeFactorsList.length := (lt_min_iff.mp hjmin).2
  have hh := (Nat.primeFactorsList_sorted n).getElem_le_getElem_of_le
    (hi := hjn) (hj := hr) hjr.le
  simpa only [List.getElem_take] using hh

theorem next_le_prime_dvd_remaining {n r p : ℕ}
    (hr : r < n.primeFactorsList.length) (hp : p.Prime)
    (hdiv : p ∣ remainingFactor n r) : n.primeFactorsList[r]'hr ≤ p := by
  have hprimes : ∀ q ∈ n.primeFactorsList.drop r, _root_.Prime q := by
    intro q hq
    exact Nat.prime_iff.mp (Nat.prime_of_mem_primeFactorsList
      ((List.drop_sublist r n.primeFactorsList).subset hq))
  have hmem : p ∈ n.primeFactorsList.drop r :=
    mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp) hprimes hdiv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hjn : r + j < n.primeFactorsList.length := by
    have hh : j < n.primeFactorsList.length - r := by
      simpa only [List.length_drop] using hj
    omega
  have hh := (Nat.primeFactorsList_sorted n).getElem_le_getElem_of_le
    (hi := hr) (hj := hjn) (Nat.le_add_right r j)
  simpa only [List.getElem_drop] using hh

/-- The remainder divisors are compared directly with the next prime factor. -/
theorem remainingFactor_rough {n r : ℕ} (hr : r < n.primeFactorsList.length)
    {y : ℝ} (hy : y ≤ (n.primeFactorsList[r]'hr : ℝ)) :
    ∀ p : ℕ, p.Prime → p ∣ remainingFactor n r → y ≤ (p : ℝ) := by
  intro p hp hd
  exact hy.trans (Nat.cast_le.mpr (next_le_prime_dvd_remaining hr hp hd))

/-- Every distinct prime factor of a y-rough number contributes at least
a factor of y. The proof actually counts distinct prime factors. -/
theorem omega_rough_le_log {u : ℕ} (hu : u ≠ 0) {x y : ℝ}
    (hux : (u : ℝ) ≤ x) (hy : 1 < y)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ u → y ≤ (p : ℝ)) :
    (LambertDigits.Arithmetic.Model.omega u : ℝ) ≤ Real.log x / Real.log y := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hrad : (∏ p ∈ u.primeFactors, (p : ℝ)) ≤ (u : ℝ) := by
    have hh : ((∏ p ∈ u.primeFactors, p : ℕ) : ℝ) ≤ (u : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hu)
        (Nat.prod_primeFactors_dvd u))
    simpa only [Nat.cast_prod] using hh
  have hlow : y ^ LambertDigits.Arithmetic.Model.omega u ≤ ∏ p ∈ u.primeFactors, (p : ℝ) := by
    calc
      y ^ LambertDigits.Arithmetic.Model.omega u = ∏ _p ∈ u.primeFactors, y := by
        simp only [prod_const, omega_primeFactors_card]
      _ ≤ ∏ p ∈ u.primeFactors, (p : ℝ) := by
        apply prod_le_prod₀
        · intro p hp
          exact hy0.le
        · intro p hp
          exact hrough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hh := Real.log_le_log (pow_pos hy0 (LambertDigits.Arithmetic.Model.omega u)) ((hlow.trans hrad).trans hux)
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ (Real.log_pos hy)).mpr hh

theorem rough_factor_omega_le_log {a u : ℕ} (ha : 0 < a) (hu : u ≠ 0)
    {x y : ℝ} (hprod : ((a * u : ℕ) : ℝ) ≤ x) (hy : 1 < y)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ u → y ≤ (p : ℝ)) :
    (LambertDigits.Arithmetic.Model.omega u : ℝ) ≤ Real.log x / Real.log y := by
  have ha1 : 1 ≤ a := Nat.succ_le_of_lt ha
  have hule : u ≤ a * u := by
    simpa only [one_mul] using Nat.mul_le_mul_right u ha1
  exact omega_rough_le_log hu ((Nat.cast_le.mpr hule).trans hprod) hy hrough

/-- The real difference form makes the absence of a coprimality assumption explicit. -/
theorem omega_factor_difference_bounds {m a u : ℕ}
    (ha : a ≠ 0) (hu : u ≠ 0) (hm : m = a * u) :
    0 ≤ (LambertDigits.Arithmetic.Model.omega m : ℝ) - LambertDigits.Arithmetic.Model.omega a ∧
      (LambertDigits.Arithmetic.Model.omega m : ℝ) - LambertDigits.Arithmetic.Model.omega a ≤ LambertDigits.Arithmetic.Model.omega u := by
  subst m
  have hlo : (LambertDigits.Arithmetic.Model.omega a : ℝ) ≤ LambertDigits.Arithmetic.Model.omega (a * u) := by
    exact_mod_cast (omega_mul_increment ha hu).1
  have hhi : (LambertDigits.Arithmetic.Model.omega (a * u) : ℝ) ≤ LambertDigits.Arithmetic.Model.omega a + LambertDigits.Arithmetic.Model.omega u := by
    exact_mod_cast omega_mul_le ha hu
  exact ⟨by linarith, by linarith⟩

/-- Plus collisions give the window with `+ k`. -/
theorem smooth_collision_window_plus {n k a u b v : ℕ} {T : ℝ}
    (ha : a ≠ 0) (hu : u ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0)
    (hn : n = a * u) (hnk : n + k = b * v)
    (hcol : LambertDigits.Arithmetic.Model.hPlus n = LambertDigits.Arithmetic.Model.hPlus (n + k))
    (hU : (LambertDigits.Arithmetic.Model.omega u : ℝ) ≤ T) (hV : (LambertDigits.Arithmetic.Model.omega v : ℝ) ≤ T) :
    |(LambertDigits.Arithmetic.Model.omega b : ℝ) - LambertDigits.Arithmetic.Model.omega a + (k : ℝ)| ≤ T := by
  obtain ⟨ha0, haU⟩ := omega_factor_difference_bounds ha hu hn
  obtain ⟨hb0, hbV⟩ := omega_factor_difference_bounds hb hv hnk
  have hgap : (LambertDigits.Arithmetic.Model.omega n : ℝ) = LambertDigits.Arithmetic.Model.omega (n + k) + (k : ℝ) := by
    exact_mod_cast (hPlus_gap_iff n k).mp hcol
  apply abs_le.mpr
  constructor <;> linarith

/-- Minus collisions give the window with `- k`; natural-number subtraction
was already resolved in the established `hMinus_gap_iff`. -/
theorem smooth_collision_window_minus {n k a u b v : ℕ} {T : ℝ}
    (ha : a ≠ 0) (hu : u ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0)
    (hn : n = a * u) (hnk : n + k = b * v)
    (hcol : LambertDigits.Arithmetic.Model.hMinus n = LambertDigits.Arithmetic.Model.hMinus (n + k))
    (hU : (LambertDigits.Arithmetic.Model.omega u : ℝ) ≤ T) (hV : (LambertDigits.Arithmetic.Model.omega v : ℝ) ≤ T) :
    |(LambertDigits.Arithmetic.Model.omega b : ℝ) - LambertDigits.Arithmetic.Model.omega a - (k : ℝ)| ≤ T := by
  obtain ⟨ha0, haU⟩ := omega_factor_difference_bounds ha hu hn
  obtain ⟨hb0, hbV⟩ := omega_factor_difference_bounds hb hv hnk
  have hgap : (LambertDigits.Arithmetic.Model.omega (n + k) : ℝ) = LambertDigits.Arithmetic.Model.omega n + (k : ℝ) := by
    exact_mod_cast (hMinus_gap_iff n k).mp hcol
  apply abs_le.mpr
  constructor <;> linarith

#check @LambertDigits.Pairs.EqualValues.omega_rough_le_log
#check @LambertDigits.Pairs.EqualValues.smooth_collision_window_plus
#check @LambertDigits.Pairs.EqualValues.smooth_collision_window_minus
#print axioms omega_rough_le_log
#print axioms smooth_collision_window_plus
#print axioms smooth_collision_window_minus

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.SourceBands
-/

/-!
# From actual large sources to finitely many bands

The prefix choice is applied to both actual sources. The smaller
of the two next primes determines the band; the Boolean orientation
specifies which prefix supplies the size decay.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- Finite data of an actual prime-list decomposition. -/
structure PrefixSourceData (n : ℕ) (z : ℝ) where
  a : ℕ
  u : ℕ
  p : ℕ
  a_pos : 0 < a
  u_pos : 0 < u
  prod : n = a * u
  a_le : (a : ℝ) ≤ z
  p_prime : p.Prime
  p_le : (p : ℝ) ≤ (n : ℝ)
  cross : z < (a : ℝ) * (p : ℝ)
  smooth : smoothAt (p : ℝ) a
  rough : ∀ q : ℕ, q.Prime → q ∣ u → (p : ℝ) ≤ (q : ℝ)

theorem exists_prefixSourceData {n : ℕ} {z : ℝ}
    (hn : n ≠ 0) (hz : 1 ≤ z) (hnz : z < (n : ℝ)) :
    Nonempty (PrefixSourceData n z) := by
  obtain ⟨P⟩ := exists_smoothPrefix hn hz hnz
  obtain ⟨ha, hu⟩ := prefixFactor_remainingFactor_ne_zero hn P.index
  have hpMem : n.primeFactorsList[P.index]'P.index_lt ∈ n.primeFactorsList :=
    List.getElem_mem _
  refine ⟨⟨prefixFactor n P.index, remainingFactor n P.index,
    n.primeFactorsList[P.index]'P.index_lt,
    Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hu,
    (prefixFactor_mul_remainingFactor hn P.index).symm, P.prefix_le,
    Nat.prime_of_mem_primeFactorsList hpMem, ?_, ?_, ?_, ?_⟩⟩
  · exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      (Nat.dvd_of_mem_primeFactorsList hpMem))
  · simpa only [Nat.cast_mul] using P.next_gt
  · intro q hq hd
    exact Nat.cast_le.mpr (prime_dvd_prefix_le_next P.index_lt hq hd)
  · exact remainingFactor_rough P.index_lt le_rfl

theorem smoothAt_of_bound {a : ℕ} {z : ℝ} (ha : 0 < a) (haz : (a : ℝ) ≤ z) :
    smoothAt z a := by
  intro q _hq hd
  exact (Nat.cast_le.mpr (Nat.le_of_dvd ha hd)).trans haz

theorem prefixSourceData_roughAt {n : ℕ} {z y : ℝ}
    (P : PrefixSourceData n z) (hy : y ≤ (P.p : ℝ)) : roughAt y P.u := by
  intro q hq hqy hd
  exact (not_lt_of_ge (hy.trans (P.rough q hq hd))) hqy

theorem prefixSourceData_omega_bound {n : ℕ} {z x y : ℝ}
    (P : PrefixSourceData n z) (hnx : (n : ℝ) ≤ x)
    (hy1 : 1 < y) (hy : y ≤ (P.p : ℝ)) :
    (LambertDigits.Arithmetic.Model.omega P.u : ℝ) ≤ Real.log x / Real.log y := by
  apply rough_factor_omega_le_log P.a_pos P.u_pos.ne'
  · simpa only [← P.prod] using hnx
  · exact hy1
  · intro q hq hd
    exact hy.trans (P.rough q hq hd)

/-- The window follows from an exact real collision equation.
The plus and minus equations are inserted below using the established
natural-number gap equivalences. -/
theorem prefixSourceData_window {n k : ℕ} {z T c : ℝ}
    (P : PrefixSourceData n z) (Q : PrefixSourceData (n + k) z)
    (hcol : (LambertDigits.Arithmetic.Model.omega n : ℝ) = LambertDigits.Arithmetic.Model.omega (n + k) + c)
    (hU : (LambertDigits.Arithmetic.Model.omega P.u : ℝ) ≤ T)
    (hV : (LambertDigits.Arithmetic.Model.omega Q.u : ℝ) ≤ T) :
    |(LambertDigits.Arithmetic.Model.omega Q.a : ℝ) - LambertDigits.Arithmetic.Model.omega P.a + c| ≤ T := by
  obtain ⟨hP0, hPU⟩ := omega_factor_difference_bounds P.a_pos.ne' P.u_pos.ne' P.prod
  obtain ⟨hQ0, hQV⟩ := omega_factor_difference_bounds Q.a_pos.ne' Q.u_pos.ne' Q.prod
  apply abs_le.mpr
  constructor <;> linarith

/-- Only actually admissible triadic bases are counted. -/
def triadicBandIndices (x : ℝ) : Finset ℕ :=
  (Icc 1 (bandIndexBound x)).filter fun j => 2 ≤ triadicBandBase x j

def orientedBandSources (height : ℕ → ℕ) (x y c : ℝ) (k : ℕ) : Finset ℕ :=
  bandSources height x y (Real.log x / Real.log y) c k true ∪
    bandSources height x y (Real.log x / Real.log y) c k false

def allBandSources (height : ℕ → ℕ) (x c : ℝ) (k : ℕ) : Finset ℕ :=
  orientedBandSources height x 2 c k ∪
    (triadicBandIndices x).biUnion
      (fun j => orientedBandSources height x (triadicBandBase x j) c k)

def bandSourceCardSum (height : ℕ → ℕ) (x c : ℝ) (k : ℕ) : ℕ :=
  (bandSources height x 2 (Real.log x / Real.log 2) c k true).card +
    (bandSources height x 2 (Real.log x / Real.log 2) c k false).card +
    ∑ j ∈ triadicBandIndices x,
      ((bandSources height x (triadicBandBase x j)
          (Real.log x / Real.log (triadicBandBase x j)) c k true).card +
        (bandSources height x (triadicBandBase x j)
          (Real.log x / Real.log (triadicBandBase x j)) c k false).card)

/-- An individual large source point belongs to the band containing
its smaller next prime. -/
theorem source_mem_orientedBandSources {height : ℕ → ℕ}
    {x y c : ℝ} {n k : ℕ} (hn : n ∈ gapSet height x k)
    (hnx : (n : ℝ) ≤ x) (hnkx : ((n + k : ℕ) : ℝ) ≤ x)
    (P : PrefixSourceData n (x ^ (1 / 3 : ℝ)))
    (Q : PrefixSourceData (n + k) (x ^ (1 / 3 : ℝ)))
    (hy : 2 ≤ y) (hylo : y ≤ min (P.p : ℝ) (Q.p : ℝ))
    (hyhi : min (P.p : ℝ) (Q.p : ℝ) ≤ y ^ 3)
    (hcol : (LambertDigits.Arithmetic.Model.omega n : ℝ) = LambertDigits.Arithmetic.Model.omega (n + k) + c) :
    n ∈ orientedBandSources height x y c k := by
  have hy1 : 1 < y := by linarith
  have hy0 : 0 < y := by linarith
  obtain ⟨hyP, hyQ⟩ := le_min_iff.mp hylo
  have hwindow := prefixSourceData_window P Q hcol
    (prefixSourceData_omega_bound P hnx hy1 hyP)
    (prefixSourceData_omega_bound Q hnkx hy1 hyQ)
  have hquotP : n / P.a = P.u := by
    calc
      n / P.a = (P.a * P.u) / P.a := congrArg (fun m : ℕ => m / P.a) P.prod
      _ = P.u := Nat.mul_div_cancel_left _ P.a_pos
  have hquotQ : (n + k) / Q.a = Q.u := by
    calc
      (n + k) / Q.a = (Q.a * Q.u) / Q.a := congrArg (fun m : ℕ => m / Q.a) Q.prod
      _ = Q.u := Nat.mul_div_cancel_left _ Q.a_pos
  have hrough : n ∈ roughSourceSet x y P.a Q.a k := by
    refine mem_filter.mpr ⟨(mem_filter.mp hn).1,
      ⟨P.u, P.prod⟩, ⟨Q.u, Q.prod⟩, ?_, ?_⟩
    · rw [hquotP]
      exact prefixSourceData_roughAt P hyP
    · rw [hquotQ]
      exact prefixSourceData_roughAt Q hyQ
  have hbase : (P.a, Q.a) ∈
      (Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊) ×ˢ (Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊) := by
    exact mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt P.a_pos, Nat.le_floor P.a_le⟩,
       mem_Icc.mpr ⟨Nat.succ_le_of_lt Q.a_pos, Nat.le_floor Q.a_le⟩⟩
  by_cases hpq : (P.p : ℝ) ≤ Q.p
  · have hpY : (P.p : ℝ) ≤ y ^ 3 := by
      simpa only [min_eq_left hpq] using hyhi
    have hlow : x ^ (1 / 3 : ℝ) / y ^ 3 < (P.a : ℝ) := by
      apply (div_lt_iff₀ (pow_pos hy0 3)).mpr
      exact P.cross.trans_le (mul_le_mul_of_nonneg_left hpY (Nat.cast_nonneg P.a))
    have hsm : smoothAt (y ^ 3) P.a := by
      intro q hq hd
      exact (P.smooth q hq hd).trans hpY
    have hpair : (P.a, Q.a) ∈ bandPairs x y (Real.log x / Real.log y) c true := by
      refine mem_filter.mpr ⟨hbase, ?_⟩
      change (x ^ (1 / 3 : ℝ) / y ^ 3 < (P.a : ℝ) ∧
        smoothAt (y ^ 3) P.a ∧ smoothAt (x ^ (1 / 3 : ℝ)) Q.a) ∧ _
      exact ⟨⟨hlow, hsm, smoothAt_of_bound Q.a_pos Q.a_le⟩, hwindow⟩
    apply mem_union.mpr
    exact Or.inl (mem_filter.mpr ⟨hn, (P.a, Q.a), hpair, hrough⟩)
  · have hqp : (Q.p : ℝ) ≤ P.p := (lt_of_not_ge hpq).le
    have hpY : (Q.p : ℝ) ≤ y ^ 3 := by
      simpa only [min_eq_right hqp] using hyhi
    have hlow : x ^ (1 / 3 : ℝ) / y ^ 3 < (Q.a : ℝ) := by
      apply (div_lt_iff₀ (pow_pos hy0 3)).mpr
      exact Q.cross.trans_le (mul_le_mul_of_nonneg_left hpY (Nat.cast_nonneg Q.a))
    have hsm : smoothAt (y ^ 3) Q.a := by
      intro q hq hd
      exact (Q.smooth q hq hd).trans hpY
    have hpair : (P.a, Q.a) ∈ bandPairs x y (Real.log x / Real.log y) c false := by
      refine mem_filter.mpr ⟨hbase, ?_⟩
      change (x ^ (1 / 3 : ℝ) / y ^ 3 < (Q.a : ℝ) ∧
        smoothAt (y ^ 3) Q.a ∧ smoothAt (x ^ (1 / 3 : ℝ)) P.a) ∧ _
      exact ⟨⟨hlow, hsm, smoothAt_of_bound P.a_pos P.a_le⟩, hwindow⟩
    apply mem_union.mpr
    exact Or.inr (mem_filter.mpr ⟨hn, (P.a, Q.a), hpair, hrough⟩)

/-- The actual large sources are covered by the finite band family.
The sole height-related hypothesis is the exact collision equation,
which is established and inserted below for both signs. -/
theorem largeGapSet_subset_allBandSources (height : ℕ → ℕ)
    {x c : ℝ} {k : ℕ} (hx : 8 ≤ x)
    (hsep : x ^ (1 / 3 : ℝ) < Real.sqrt x) (hk : (k : ℝ) ≤ Real.sqrt x)
    (hrelation : ∀ n : ℕ, height n = height (n + k) →
      (LambertDigits.Arithmetic.Model.omega n : ℝ) = LambertDigits.Arithmetic.Model.omega (n + k) + c) :
    largeGapSet height x k ⊆ allBandSources height x c k := by
  intro n hn
  have hnGap : n ∈ gapSet height x k := (mem_filter.mp hn).1
  have hnLarge : 2 * Real.sqrt x < ((n + k : ℕ) : ℝ) := (mem_filter.mp hn).2
  have hnI : n ∈ Icc 1 ⌊x⌋₊ := (mem_filter.mp hnGap).1
  have hnBounds := mem_Icc.mp hnI
  have hnkBound : n + k ≤ ⌊x⌋₊ := (mem_filter.mp hnGap).2.1
  have hcol := hrelation n (mem_filter.mp hnGap).2.2
  have hx0 : 0 ≤ x := by linarith
  have hnx : (n : ℝ) ≤ x :=
    (Nat.cast_le.mpr hnBounds.2).trans (Nat.floor_le hx0)
  have hnkx : ((n + k : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr hnkBound).trans (Nat.floor_le hx0)
  have hnPos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hnBounds.1
  have hnkPos : 0 < n + k := hnPos.trans_le (Nat.le_add_right n k)
  have hnl : Real.sqrt x < (n : ℝ) := by
    rw [Nat.cast_add] at hnLarge
    linarith
  have hz : 1 ≤ x ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hzn : x ^ (1 / 3 : ℝ) < (n : ℝ) := hsep.trans hnl
  have hznk : x ^ (1 / 3 : ℝ) < ((n + k : ℕ) : ℝ) :=
    hzn.trans_le (Nat.cast_le.mpr (Nat.le_add_right n k))
  obtain ⟨P⟩ := exists_prefixSourceData hnPos.ne' hz hzn
  obtain ⟨Q⟩ := exists_prefixSourceData hnkPos.ne' hz hznk
  have hp2 : 2 ≤ min (P.p : ℝ) (Q.p : ℝ) := by
    apply le_min
    · exact_mod_cast P.p_prime.two_le
    · exact_mod_cast Q.p_prime.two_le
  have hpx : min (P.p : ℝ) (Q.p : ℝ) ≤ x :=
    (min_le_left _ _).trans (P.p_le.trans hnx)
  rcases finite_triadic_band_cover hx hp2 hpx with hEnd | ⟨j, hj1, hjB, hj2, hjlo, hjhi⟩
  · have hhi : min (P.p : ℝ) (Q.p : ℝ) ≤ (2 : ℝ) ^ 3 := by
      simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using hEnd.2
    apply mem_union.mpr
    exact Or.inl (source_mem_orientedBandSources hnGap hnx hnkx P Q
      (by norm_num) hEnd.1 hhi hcol)
  · apply mem_union.mpr
    apply Or.inr
    apply mem_biUnion.mpr
    refine ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hjB⟩, hj2⟩, ?_⟩
    exact source_mem_orientedBandSources hnGap hnx hnkx P Q hj2 hjlo hjhi hcol

theorem allBandSources_card_le (height : ℕ → ℕ) (x c : ℝ) (k : ℕ) :
    (allBandSources height x c k).card ≤ bandSourceCardSum height x c k := by
  have hend : (orientedBandSources height x 2 c k).card ≤
      (bandSources height x 2 (Real.log x / Real.log 2) c k true).card +
        (bandSources height x 2 (Real.log x / Real.log 2) c k false).card :=
    card_union_le _ _
  have hrest : ((triadicBandIndices x).biUnion
        (fun j => orientedBandSources height x (triadicBandBase x j) c k)).card ≤
      ∑ j ∈ triadicBandIndices x,
        ((bandSources height x (triadicBandBase x j)
            (Real.log x / Real.log (triadicBandBase x j)) c k true).card +
          (bandSources height x (triadicBandBase x j)
            (Real.log x / Real.log (triadicBandBase x j)) c k false).card) := by
    calc
      _ ≤ ∑ j ∈ triadicBandIndices x,
          (orientedBandSources height x (triadicBandBase x j) c k).card := card_biUnion_le
      _ ≤ _ := sum_le_sum (fun j _hj => card_union_le _ _)
  exact (card_union_le _ _).trans (add_le_add hend hrest)

theorem largeGap_card_le_band_sum (height : ℕ → ℕ)
    {x c : ℝ} {k : ℕ} (hx : 8 ≤ x)
    (hsep : x ^ (1 / 3 : ℝ) < Real.sqrt x) (hk : (k : ℝ) ≤ Real.sqrt x)
    (hrelation : ∀ n : ℕ, height n = height (n + k) →
      (LambertDigits.Arithmetic.Model.omega n : ℝ) = LambertDigits.Arithmetic.Model.omega (n + k) + c) :
    (largeGapSet height x k).card ≤ bandSourceCardSum height x c k :=
  (card_le_card (largeGapSet_subset_allBandSources height hx hsep hk hrelation)).trans
    (allBandSources_card_le height x c k)

/-- Plus sources: no additional arithmetic hypothesis. -/
theorem largeGapPlus_card_le_band_sum {x : ℝ} {k : ℕ} (hx : 8 ≤ x)
    (hsep : x ^ (1 / 3 : ℝ) < Real.sqrt x) (hk : (k : ℝ) ≤ Real.sqrt x) :
    (largeGapSet LambertDigits.Arithmetic.Model.hPlus x k).card ≤
      bandSourceCardSum LambertDigits.Arithmetic.Model.hPlus x (k : ℝ) k := by
  apply largeGap_card_le_band_sum LambertDigits.Arithmetic.Model.hPlus hx hsep hk
  intro n hcol
  exact_mod_cast (hPlus_gap_iff n k).mp hcol

/-- Minus sources: natural-number subtraction is resolved
by the previously established gap equivalence. -/
theorem largeGapMinus_card_le_band_sum {x : ℝ} {k : ℕ} (hx : 8 ≤ x)
    (hsep : x ^ (1 / 3 : ℝ) < Real.sqrt x) (hk : (k : ℝ) ≤ Real.sqrt x) :
    (largeGapSet LambertDigits.Arithmetic.Model.hMinus x k).card ≤
      bandSourceCardSum LambertDigits.Arithmetic.Model.hMinus x (-(k : ℝ)) k := by
  apply largeGap_card_le_band_sum LambertDigits.Arithmetic.Model.hMinus hx hsep hk
  intro n hcol
  have hh : (LambertDigits.Arithmetic.Model.omega (n + k) : ℝ) = LambertDigits.Arithmetic.Model.omega n + (k : ℝ) := by
    exact_mod_cast (hMinus_gap_iff n k).mp hcol
  linarith

#check @LambertDigits.Pairs.EqualValues.largeGapPlus_card_le_band_sum
#check @LambertDigits.Pairs.EqualValues.largeGapMinus_card_le_band_sum
#print axioms largeGapPlus_card_le_band_sum
#print axioms largeGapMinus_card_le_band_sum

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.BandSummation
-/

/-!
# Summing both orientations of all actual bands

The theorem takes only pointwise numerical bounds on the actual band
cardinalities. The fixed constant is independent of x, the gap,
and the number of bands that are actually nonempty.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

theorem triadicBandIndices_subset_range (x : ℝ) :
    triadicBandIndices x ⊆ range (bandIndexBound x + 1) := by
  intro j hj
  have hle : j ≤ bandIndexBound x := (mem_Icc.mp (mem_filter.mp hj).1).2
  exact mem_range.mpr (Nat.lt_succ_of_le hle)

theorem actual_band_weights_sum_le (x : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    (∑ j ∈ triadicBandIndices x, bandWeight ((3 : ℝ) ^ j)) + bandWeight T ≤
      60 * (48 : ℝ) ^ 4 := by
  have hsum : (∑ j ∈ triadicBandIndices x, bandWeight ((3 : ℝ) ^ j)) ≤
      ∑ j ∈ range (bandIndexBound x + 1), bandWeight ((3 : ℝ) ^ j) := by
    apply sum_le_sum_of_subset_of_nonneg (triadicBandIndices_subset_range x)
    intro j _hj _hnot
    exact bandWeight_nonneg (by positivity)
  exact (add_le_add hsum le_rfl).trans
    (triadic_band_sum_with_end_le (bandIndexBound x + 1) hT)

/-- Two orientations cost exactly one additional factor of two. -/
theorem bandSourceCardSum_le (height : ℕ → ℕ) (x c : ℝ) (k : ℕ)
    {M : ℝ} (hM : 0 ≤ M) (hT : 1 ≤ Real.log x / Real.log 2)
    (hEnd : ∀ left : Bool,
      ((bandSources height x 2 (Real.log x / Real.log 2) c k left).card : ℝ) ≤
        M * bandWeight (Real.log x / Real.log 2))
    (hBands : ∀ j ∈ triadicBandIndices x, ∀ left : Bool,
      ((bandSources height x (triadicBandBase x j)
          (Real.log x / Real.log (triadicBandBase x j)) c k left).card : ℝ) ≤
        M * bandWeight ((3 : ℝ) ^ j)) :
    (bandSourceCardSum height x c k : ℝ) ≤ 120 * (48 : ℝ) ^ 4 * M := by
  have hEndBoth :
      ((bandSources height x 2 (Real.log x / Real.log 2) c k true).card : ℝ) +
          ((bandSources height x 2 (Real.log x / Real.log 2) c k false).card : ℝ) ≤
        (2 * M) * bandWeight (Real.log x / Real.log 2) := by
    have hleft := hEnd true
    have hright := hEnd false
    linarith
  have hTriadicBoth :
      (∑ j ∈ triadicBandIndices x,
        (((bandSources height x (triadicBandBase x j)
            (Real.log x / Real.log (triadicBandBase x j)) c k true).card : ℝ) +
          ((bandSources height x (triadicBandBase x j)
            (Real.log x / Real.log (triadicBandBase x j)) c k false).card : ℝ))) ≤
        ∑ j ∈ triadicBandIndices x, (2 * M) * bandWeight ((3 : ℝ) ^ j) := by
    apply sum_le_sum
    intro j hj
    have hleft := hBands j hj true
    have hright := hBands j hj false
    linarith
  simp only [bandSourceCardSum, Nat.cast_add, Nat.cast_sum]
  calc
    _ ≤ (2 * M) * bandWeight (Real.log x / Real.log 2) +
        ∑ j ∈ triadicBandIndices x, (2 * M) * bandWeight ((3 : ℝ) ^ j) :=
      add_le_add hEndBoth hTriadicBoth
    _ = (2 * M) * ((∑ j ∈ triadicBandIndices x, bandWeight ((3 : ℝ) ^ j)) +
        bandWeight (Real.log x / Real.log 2)) := by
      rw [mul_add, mul_sum]
      ring
    _ ≤ (2 * M) * (60 * (48 : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left (actual_band_weights_sum_le x hT) (by positivity)
    _ = 120 * (48 : ℝ) ^ 4 * M := by ring

/-- A variant with the triadic parameter 3^j inserted exactly. -/
theorem bandSourceCardSum_le_of_triadic_bounds (height : ℕ → ℕ)
    (x c : ℝ) (k : ℕ) {M : ℝ} (hM : 0 ≤ M) (hx : 1 < x)
    (hT : 1 ≤ Real.log x / Real.log 2)
    (hEnd : ∀ left : Bool,
      ((bandSources height x 2 (Real.log x / Real.log 2) c k left).card : ℝ) ≤
        M * bandWeight (Real.log x / Real.log 2))
    (hBands : ∀ j ∈ triadicBandIndices x, ∀ left : Bool,
      ((bandSources height x (triadicBandBase x j)
          ((3 : ℝ) ^ j) c k left).card : ℝ) ≤ M * bandWeight ((3 : ℝ) ^ j)) :
    (bandSourceCardSum height x c k : ℝ) ≤ 120 * (48 : ℝ) ^ 4 * M := by
  apply bandSourceCardSum_le height x c k hM hT hEnd
  intro j hj left
  simpa only [triadicBand_parameter hx] using hBands j hj left

#check @LambertDigits.Pairs.EqualValues.bandSourceCardSum_le
#check @LambertDigits.Pairs.EqualValues.bandSourceCardSum_le_of_triadic_bounds
#print axioms bandSourceCardSum_le_of_triadic_bounds

end LambertDigits.Pairs.EqualValues

/-! ## Component LambertDigits.Pairs.EqualValues.LargeSources
-/

/-!
# The large-source contract without an arithmetic assumption

One common fixed threshold handles every real x above it.
The actual sources are covered first; then both orientations
of the finite band family are summed.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- General connection to the already established band Gaussian bound.
The gap equation assumed here is derived directly from the concrete
height functions in the two public endpoints. -/
theorem large_sources_gauss_bound_of_gap_equation
    (height : ℕ → ℕ) (shift : ℕ → ℝ)
    (habs : ∀ k : ℕ, |shift k| = (k : ℝ))
    (hrelation : ∀ n k : ℕ, height n = height (n + k) →
      (LambertDigits.Arithmetic.Model.omega n : ℝ) = LambertDigits.Arithmetic.Model.omega (n + k) + shift k) :
    largeSourcesGaussBound height := by
  obtain ⟨C₀, hC₀, hBand⟩ := exists_bandSources_gaussian
  let B : ℝ := (34 : ℝ) * 2 ^ (34 : ℕ)
  let C : ℝ := 120 * (48 : ℝ) ^ 4 * epsBandConstant C₀
  let X : ℝ := max roughSieveThreshold (epsArithmeticThreshold C₀)
  have hCb : 0 < epsBandConstant C₀ := epsBandConstant_pos C₀
  have hC : 0 < C := by dsimp [C]; positivity
  have hX1 : 1 ≤ X := by
    have hs := sources_thresholds hC₀
      (show epsArithmeticThreshold C₀ ≤ X from le_max_right _ _)
    exact hs.2.1.le
  refine ⟨B, C, by dsimp [B]; positivity, hC, X, hX1, ?_⟩
  intro x hx k hk1 _hkK hklam
  have hxA : epsArithmeticThreshold C₀ ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hx512, hx1, hlam, _hClam, _hQ2, _hQlam, _hsixth, hsqrt, hroot⟩ :=
    sources_thresholds hC₀ hxA
  have hx8 : 8 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk1
  have hksqrt : (k : ℝ) ≤ Real.sqrt x := hklam.trans hsqrt
  let G : ℝ :=
    Real.exp (-((1 / 40000 : ℝ) * (k : ℝ) ^ 2 / Real.log (Real.log x))) /
      Real.sqrt (Real.log (Real.log x))
  let M : ℝ := epsBandConstant C₀ * x * primeRatio k ^ 34 * G
  have hG0 : 0 ≤ G := by
    dsimp [G]
    exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hRatio0 : 0 ≤ primeRatio k := primeRatio_nonneg k
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEndT : 1 ≤ Real.log x / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    simpa only [one_mul] using
      Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ x by linarith)
  have hrootBounds := cubeRoot_bounds_of_large hx512
  have hEndX : (2 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by linarith [hrootBounds.1]
  have hEndCube : (2 : ℝ) ^ 3 ≤ x := by
    calc
      (2 : ℝ) ^ 3 = 8 := by norm_num
      _ ≤ x := hx8
  have hEnd : ∀ left : Bool,
      ((bandSources height x 2 (Real.log x / Real.log 2) (shift k) k left).card : ℝ) ≤
        M * bandWeight (Real.log x / Real.log 2) := by
    intro left
    exact hBand height x hx k hk hklam 2 (by norm_num) hEndX hEndCube hEndT
      (shift k) (habs k) left
  have hTriadic : ∀ j ∈ triadicBandIndices x, ∀ left : Bool,
      ((bandSources height x (triadicBandBase x j)
          (Real.log x / Real.log (triadicBandBase x j)) (shift k) k left).card : ℝ) ≤
        M * bandWeight ((3 : ℝ) ^ j) := by
    intro j hj left
    have hjI := mem_Icc.mp (mem_filter.mp hj).1
    have hy2 : 2 ≤ triadicBandBase x j := (mem_filter.mp hj).2
    have hthree : (3 : ℝ) ≤ (3 : ℝ) ^ j := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hjI.1)
    have hExp : 1 / (3 : ℝ) ^ j ≤ (1 / 3 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hthree
    have hyX : triadicBandBase x j ≤ x ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le hExp
    have hyCube : (triadicBandBase x j) ^ 3 ≤ x :=
      triadicBandBase_cube_le hx1.le hjI.1
    have hTj : 1 ≤ Real.log x / Real.log (triadicBandBase x j) := by
      linarith [triadicBand_parameter_ge_three hx1 hjI.1]
    calc
      _ ≤ M * bandWeight (Real.log x / Real.log (triadicBandBase x j)) :=
        hBand height x hx k hk hklam (triadicBandBase x j) hy2 hyX hyCube hTj
          (shift k) (habs k) left
      _ = M * bandWeight ((3 : ℝ) ^ j) := by rw [triadicBand_parameter hx1 j]
  have hsum := bandSourceCardSum_le height x (shift k) k hM0 hEndT hEnd hTriadic
  have hcover : ((largeGapSet height x k).card : ℝ) ≤
      (bandSourceCardSum height x (shift k) k : ℝ) := by
    exact Nat.cast_le.mpr (largeGap_card_le_band_sum height hx8 hroot hksqrt
      (fun n hcol => hrelation n k hcol))
  have hweight : primeRatio k ^ (34 : ℕ) ≤ primeWeight B k := by
    simpa only [B, Nat.cast_ofNat] using primeRatio_pow_le_primeWeight k 34
  change ((largeGapSet height x k).card : ℝ) ≤ C * x * primeWeight B k * G
  calc
    _ ≤ (bandSourceCardSum height x (shift k) k : ℝ) := hcover
    _ ≤ 120 * (48 : ℝ) ^ 4 * M := hsum
    _ = C * x * primeRatio k ^ 34 * G := by dsimp [C, M]; ring
    _ ≤ C * x * primeWeight B k * G :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hweight (mul_nonneg hC.le hx0)) hG0

/-- The local Gaussian bound for large plus sources is fully supplied. -/
theorem large_sources_plus_bound : largeSourcesPlusBound := by
  apply large_sources_gauss_bound_of_gap_equation LambertDigits.Arithmetic.Model.hPlus (fun k => (k : ℝ))
  · intro k
    exact abs_of_nonneg (Nat.cast_nonneg k)
  · intro n k hcol
    exact_mod_cast (hPlus_gap_iff n k).mp hcol

/-- The same established band argument applies to the minus height. -/
theorem large_sources_minus_bound : largeSourcesMinusBound := by
  apply large_sources_gauss_bound_of_gap_equation LambertDigits.Arithmetic.Model.hMinus (fun k => -(k : ℝ))
  · intro k
    rw [abs_neg]
    exact abs_of_nonneg (Nat.cast_nonneg k)
  · intro n k hcol
    have hh : (LambertDigits.Arithmetic.Model.omega (n + k) : ℝ) = LambertDigits.Arithmetic.Model.omega n + (k : ℝ) := by
      exact_mod_cast (hMinus_gap_iff n k).mp hcol
    linarith

#check @LambertDigits.Pairs.EqualValues.large_sources_plus_bound
#check @LambertDigits.Pairs.EqualValues.large_sources_minus_bound
#print axioms large_sources_plus_bound
#print axioms large_sources_minus_bound

end LambertDigits.Pairs.EqualValues
