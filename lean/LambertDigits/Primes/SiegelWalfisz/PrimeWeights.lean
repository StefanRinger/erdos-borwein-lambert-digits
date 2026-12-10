import LambertDigits.Primes.SiegelWalfisz.Assumptions
import LambertDigits.Digits.Foundation.Vendored.Prime.MertensPrimeReciprocal
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp

/-! # Character-independent removal of smoothing from the horizontal Euler weight

The estimate uses the elementary upper Mertens theorem.
No PNT or Siegel--Walfisz input is used.
-/

set_option autoImplicit false

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Interval Classical

namespace LambertDigits.Primes.SiegelWalfisz

def primeLogCoefficient (n : ℕ) : ℝ :=
  if n.Prime then Real.log n / n else 0

def primeLogMass (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, primeLogCoefficient n

def primeTailKernel (y x : ℝ) : ℝ :=
  x ^ (-1 / Real.log y) / Real.log x

def primeTailKernelDeriv (y x : ℝ) : ℝ :=
  -(x ^ (-1 / Real.log y - 1) *
    ((1 / Real.log y) * Real.log x + 1) / (Real.log x) ^ (2 : ℕ))

def primeExpTail (x : ℝ) (n : ℕ) : ℝ :=
  if n.Prime ∧ x < (n : ℝ) then (n : ℝ) ^ (-1 - 1 / Real.log x) else 0

def primePrefixLog (x : ℝ) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ℝ) ≤ x then (Real.log n / n) / Real.log x else 0

def primeCutError (x : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then
    |(n : ℝ) ^ (-1 / Real.log x) - (if (n : ℝ) ≤ x then 1 else 0)| / n
  else 0

theorem primeLogCoefficient_nonneg (n : ℕ) : 0 ≤ primeLogCoefficient n := by
  by_cases hp : n.Prime
  · rw [primeLogCoefficient, if_pos hp]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))
      (Nat.cast_nonneg n)
  · simp [primeLogCoefficient, hp]

theorem primeLogMass_nonneg (x : ℝ) : 0 ≤ primeLogMass x :=
  Finset.sum_nonneg fun n _ => primeLogCoefficient_nonneg n

theorem primeLogMass_eq_mertens (x : ℝ) :
    primeLogMass x = PrimeGapNormality.Prime.mertensPrimeLogOverSum ⌊x⌋₊ := by
  simp [primeLogMass, primeLogCoefficient,
    PrimeGapNormality.Prime.mertensPrimeLogOverSum,
    Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]

/-- The existing upper Mertens-I theorem suffices for all real endpoints. -/
theorem primeLogMass_le {x : ℝ} (hx : 2 ≤ x) :
    primeLogMass x ≤ 11 * Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  have hfloorpos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith : 1 ≤ x)
  have hfloorR : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hfloorpos
  have hlogfloor : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log hfloorR (Nat.floor_le hx0)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hlog2x : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by ring,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [primeLogMass_eq_mertens]
  have hm := PrimeGapNormality.Prime.mertensPrimeLogOverSum_le_log_add hfloorpos
  rw [hlog4] at hm
  linarith

/-- The ordinary derivative of the smooth Abel kernel, away from 0 and 1. -/
theorem hasDerivAt_primeTailKernel (y : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (primeTailKernel y) (primeTailKernelDeriv y x) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hp : x ^ (-1 / Real.log y) * x⁻¹ =
      x ^ (-1 / Real.log y - 1) := by
    simp only [Real.rpow_sub hx0, Real.rpow_one, div_eq_mul_inv]
  have hd := (Real.hasDerivAt_rpow_const (p := -1 / Real.log y)
    (Or.inl hx0.ne')).fun_div (Real.hasDerivAt_log hx0.ne') hlog
  have he : ((-1 / Real.log y) * x ^ (-1 / Real.log y - 1) * Real.log x -
      x ^ (-1 / Real.log y) * x⁻¹) / (Real.log x) ^ (2 : ℕ) =
      primeTailKernelDeriv y x := by
    rw [hp]
    dsimp [primeTailKernelDeriv]
    ring
  change HasDerivAt (fun u : ℝ => u ^ (-1 / Real.log y) / Real.log u)
    (primeTailKernelDeriv y x) x
  simpa only [he] using hd

theorem continuousOn_primeTailKernelDeriv {y B : ℝ} (hy : 2 ≤ y) :
    ContinuousOn (primeTailKernelDeriv y) (Set.Icc y B) := by
  intro x hx
  have hx1 : 1 < x := by linarith [hx.1]
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  have hp : ContinuousAt (fun v : ℝ => v ^ (-1 / Real.log y - 1)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).continuousAt
  have hl := Real.continuousAt_log hx0.ne'
  exact (((hp.mul ((continuousAt_const.mul hl).add continuousAt_const)).div
    (hl.pow 2) (pow_ne_zero 2 hlog)).neg).continuousWithinAt

theorem primeTailKernel_nonneg {y x : ℝ} (hx : 1 < x) :
    0 ≤ primeTailKernel y x := by
  exact div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)
    (Real.log_pos hx).le

/-- Pointwise derivative-weight comparison underlying the finite tail bound. -/
theorem primeTailKernelDeriv_mass_le {y x : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    -(primeTailKernelDeriv y x) * primeLogMass x ≤
      (22 * (1 / Real.log y)) * x ^ (-1 / Real.log y - 1) := by
  have hy1 : 1 < y := by linarith
  have hx1 : 1 < x := lt_of_lt_of_le hy1 hyx
  have hly : 0 < Real.log y := Real.log_pos hy1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hdelta : 0 < 1 / Real.log y := by positivity
  have hinv : 1 / Real.log x ≤ 1 / Real.log y :=
    one_div_le_one_div_of_le hly (Real.log_le_log (by linarith) hyx)
  have hnonneg : 0 ≤ -(primeTailKernelDeriv y x) := by
    dsimp [primeTailKernelDeriv]
    simp only [neg_neg]
    positivity
  calc
    _ ≤ -(primeTailKernelDeriv y x) * (11 * Real.log x) :=
      mul_le_mul_of_nonneg_left (primeLogMass_le (hy.trans hyx)) hnonneg
    _ = (11 * x ^ (-1 / Real.log y - 1)) *
        ((1 / Real.log y) + 1 / Real.log x) := by
      dsimp [primeTailKernelDeriv]
      field_simp [hlx.ne']
      <;> ring
    _ ≤ (11 * x ^ (-1 / Real.log y - 1)) * (2 * (1 / Real.log y)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem primeTailKernel_mass_le {y B : ℝ} (hy : 2 ≤ y) (hyB : y ≤ B) :
    primeTailKernel y B * primeLogMass B ≤ 11 := by
  have hB1 : 1 < B := by linarith
  have hlB : 0 < Real.log B := Real.log_pos hB1
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hp : B ^ (-1 / Real.log y) ≤ (1 : ℝ) :=
    Real.rpow_le_one_of_one_le_of_nonpos hB1.le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hly.le)
  calc
    _ ≤ primeTailKernel y B * (11 * Real.log B) :=
      mul_le_mul_of_nonneg_left (primeLogMass_le (hy.trans hyB))
        (primeTailKernel_nonneg hB1)
    _ = 11 * B ^ (-1 / Real.log y) := by
      dsimp [primeTailKernel]
      field_simp [hlB.ne']
      <;> ring
    _ ≤ 11 * 1 := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = 11 := by ring

/-- Finite Abel summation; dropping only terms of the verified sign gives 33. -/
theorem primeExpTail_interval_le {y B : ℝ} (hy : 2 ≤ y) (hyB : y ≤ B) :
    (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊B⌋₊,
      if n.Prime then (n : ℝ) ^ (-1 - 1 / Real.log y) else 0) ≤ 33 := by
  have hy0 : 0 ≤ y := by linarith
  have hy1 : 1 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy1
  have hdelta : 0 < 1 / Real.log y := by positivity
  have hdiff : ∀ x ∈ Set.Icc y B, DifferentiableAt ℝ (primeTailKernel y) x := by
    intro x hx
    exact (hasDerivAt_primeTailKernel y (by linarith [hx.1])).differentiableAt
  have hderivEq : Set.EqOn (deriv (primeTailKernel y)) (primeTailKernelDeriv y)
      (Set.Icc y B) := by
    intro x hx
    exact (hasDerivAt_primeTailKernel y (by linarith [hx.1])).deriv
  have hderivInt : IntegrableOn (deriv (primeTailKernel y)) (Set.Icc y B) :=
    (continuousOn_primeTailKernelDeriv hy).integrableOn_Icc.congr_fun
      hderivEq.symm measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul primeLogCoefficient hy0 hyB
    hdiff hderivInt
  have hsum :
      (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊B⌋₊,
        if n.Prime then (n : ℝ) ^ (-1 - 1 / Real.log y) else 0) =
      primeTailKernel y B * primeLogMass B - primeTailKernel y y * primeLogMass y -
        ∫ x in Set.Ioc y B, deriv (primeTailKernel y) x * primeLogMass x := by
    convert habel using 1 <;> try rfl
    apply Finset.sum_congr rfl
    intro n hn
    have hyn : y < (n : ℝ) :=
      (Nat.floor_lt hy0).mp (Finset.mem_Ioc.mp hn).1
    have hn1 : 1 < (n : ℝ) := lt_trans hy1 hyn
    have hn0 : 0 < (n : ℝ) := zero_lt_one.trans hn1
    have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
    by_cases hp : n.Prime
    · simp only [primeLogCoefficient, if_pos hp, primeTailKernel]
      have hr : (n : ℝ) ^ (-1 - 1 / Real.log y) =
          (n : ℝ) ^ (-1 / Real.log y) / n := by
        rw [show -1 - 1 / Real.log y = -1 / Real.log y - 1 by ring,
          Real.rpow_sub hn0, Real.rpow_one]
      rw [hr]
      field_simp [hln, hn0.ne']
      <;> ring
    · simp [primeLogCoefficient, hp]
  have hleftInt : IntegrableOn
      (fun x => -(deriv (primeTailKernel y) x * primeLogMass x)) (Set.Ioc y B) := by
    have hh := (integrableOn_mul_sum_Icc primeLogCoefficient (m := 0) hy0 hderivInt).neg
    exact hh.mono_set Set.Ioc_subset_Icc_self
  have hpowCont : ContinuousOn (fun x : ℝ => x ^ (-1 / Real.log y - 1))
      (Set.Icc y B) := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const
      (Or.inl (by linarith [hx.1] : x ≠ 0))).continuousAt.continuousWithinAt
  have hrightInt : IntegrableOn
      (fun x : ℝ => (22 * (1 / Real.log y)) * x ^ (-1 / Real.log y - 1))
      (Set.Ioc y B) :=
    (hpowCont.const_mul _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hintle :
      (∫ x in Set.Ioc y B, -(deriv (primeTailKernel y) x * primeLogMass x)) ≤
        ∫ x in Set.Ioc y B,
          (22 * (1 / Real.log y)) * x ^ (-1 / Real.log y - 1) := by
    apply integral_mono_ae hleftInt hrightInt
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [hderivEq ⟨hx.1.le, hx.2⟩]
    simpa only [neg_mul] using primeTailKernelDeriv_mass_le hy hx.1.le
  have hintEq :
      (∫ x in Set.Ioc y B,
        (22 * (1 / Real.log y)) * x ^ (-1 / Real.log y - 1)) =
      22 * (y ^ (-1 / Real.log y) - B ^ (-1 / Real.log y)) := by
    rw [← intervalIntegral.integral_of_le hyB, intervalIntegral.integral_const_mul]
    have hr : -1 / Real.log y - 1 ≠ (-1 : ℝ) := by
      have hh : -1 / Real.log y = -(1 / Real.log y) := by ring
      rw [hh]
      linarith
    have hzero : (0 : ℝ) ∉ Set.uIcc y B := by
      rw [Set.uIcc_of_le hyB]
      intro hz
      linarith [hz.1]
    rw [integral_rpow (Or.inr ⟨hr, hzero⟩)]
    rw [show -1 / Real.log y - 1 + 1 = -1 / Real.log y by ring]
    field_simp [hly.ne']
    <;> ring
  have hyPow : y ^ (-1 / Real.log y) ≤ (1 : ℝ) :=
    Real.rpow_le_one_of_one_le_of_nonpos hy1.le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hly.le)
  have hBPow : 0 ≤ B ^ (-1 / Real.log y) :=
    Real.rpow_nonneg (by linarith) _
  have hint :
      (∫ x in Set.Ioc y B, -(deriv (primeTailKernel y) x * primeLogMass x)) ≤ 22 := by
    rw [hintEq] at hintle
    linarith
  have hupper := primeTailKernel_mass_le hy hyB
  have hlower : 0 ≤ primeTailKernel y y * primeLogMass y :=
    mul_nonneg (primeTailKernel_nonneg hy1) (primeLogMass_nonneg y)
  rw [hsum]
  have hneg : -(∫ x in Set.Ioc y B,
      deriv (primeTailKernel y) x * primeLogMass x) =
      ∫ x in Set.Ioc y B, -(deriv (primeTailKernel y) x * primeLogMass x) :=
    (integral_neg _).symm
  linarith

theorem primeExpTail_nonneg (x : ℝ) (n : ℕ) : 0 ≤ primeExpTail x n := by
  dsimp [primeExpTail]
  split_ifs <;> positivity

theorem sum_range_primeExpTail_le {x : ℝ} (hx : 2 ≤ x) (N : ℕ) :
    (∑ n ∈ Finset.range N, primeExpTail x n) ≤ 33 := by
  let B : ℝ := max x (N : ℝ)
  let F : Finset ℕ := (Finset.range N).filter (fun n => x < (n : ℝ))
  have hx0 : 0 ≤ x := by linarith
  have hF : F ⊆ Finset.Ioc ⌊x⌋₊ ⌊B⌋₊ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnN, hxn⟩
    refine Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hx0).mpr hxn, ?_⟩
    apply Nat.le_floor
    have hnR : (n : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hnN
    exact hnR.le.trans (le_max_right x (N : ℝ))
  have heq : (∑ n ∈ Finset.range N, primeExpTail x n) =
      ∑ n ∈ F, if n.Prime then (n : ℝ) ^ (-1 - 1 / Real.log x) else 0 := by
    simp only [F, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp : n.Prime <;> by_cases hxn : x < (n : ℝ) <;>
      simp [primeExpTail, hp, hxn]
  rw [heq]
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hF ?_)
    (primeExpTail_interval_le hx (le_max_left _ _))
  intro n _ _
  split_ifs <;> positivity

theorem summable_primeExpTail {x : ℝ} (hx : 2 ≤ x) : Summable (primeExpTail x) :=
  summable_of_sum_range_le (primeExpTail_nonneg x) (sum_range_primeExpTail_le hx)

theorem tsum_primeExpTail_le {x : ℝ} (hx : 2 ≤ x) :
    (∑' n : ℕ, primeExpTail x n) ≤ 33 :=
  Real.tsum_le_of_sum_range_le (primeExpTail_nonneg x) (sum_range_primeExpTail_le hx)

/-- The prefix is finite and its entire normalized mass is at most eleven. -/
theorem primePrefixLog_sum {x : ℝ} (hx : 2 ≤ x) :
    Summable (primePrefixLog x) ∧ (∑' n : ℕ, primePrefixLog x n) ≤ 11 := by
  let S : Finset ℕ := (⌊x⌋₊).primesLE
  have hx0 : 0 ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hzero : ∀ n ∉ S, primePrefixLog x n = 0 := by
    intro n hn
    by_cases hp : n.Prime ∧ (n : ℝ) ≤ x
    · exfalso
      exact hn (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hx0).mpr hp.2, hp.1⟩)
    · simp [primePrefixLog, hp]
  have hsum : HasSum (primePrefixLog x) (∑ n ∈ S, primePrefixLog x n) :=
    hasSum_sum_of_ne_finset_zero hzero
  have hfinite : (∑ n ∈ S, primePrefixLog x n) = primeLogMass x / Real.log x := by
    rw [primeLogMass_eq_mertens, PrimeGapNormality.Prime.mertensPrimeLogOverSum,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hmem := Nat.mem_primesLE.mp hn
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hmem.1
    simp [primePrefixLog, hmem.2, hnx]
  rw [hfinite] at hsum
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  apply (div_le_iff₀ hlog).mpr
  exact primeLogMass_le hx

theorem primeCutError_nonneg (x : ℝ) (n : ℕ) : 0 ≤ primeCutError x n := by
  dsimp [primeCutError]
  split_ifs <;> positivity

theorem primeCutError_le_prefix_add_tail {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    primeCutError x n ≤ primePrefixLog x n + primeExpTail x n := by
  by_cases hp : n.Prime
  · have hn1 : 1 < (n : ℝ) := by exact_mod_cast hp.one_lt
    have hn0 : 0 < (n : ℝ) := zero_lt_one.trans hn1
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have hpow0 : 0 ≤ (n : ℝ) ^ (-1 / Real.log x) := Real.rpow_nonneg hn0.le _
    have hpow1 : (n : ℝ) ^ (-1 / Real.log x) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1.le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hlx.le)
    by_cases hnx : (n : ℝ) ≤ x
    · have hpowEq : (n : ℝ) ^ (-1 / Real.log x) =
          Real.exp (-(Real.log n / Real.log x)) := by
        rw [Real.rpow_def_of_pos hn0]
        congr 1
        ring
      have he := Real.add_one_le_exp (-(Real.log n / Real.log x))
      have hnum : 1 - (n : ℝ) ^ (-1 / Real.log x) ≤
          Real.log n / Real.log x := by rw [hpowEq]; linarith
      simp only [primeCutError, primePrefixLog, primeExpTail, hp, hnx,
        not_lt.mpr hnx, and_self, and_false, if_true, if_false, add_zero]
      rw [abs_of_nonpos (sub_nonpos.mpr hpow1)]
      calc
        _ = (1 - (n : ℝ) ^ (-1 / Real.log x)) / n := by congr 1; ring
        _ ≤ (Real.log n / Real.log x) / n :=
          div_le_div_of_nonneg_right hnum hn0.le
        _ = _ := by ring
    · have hxn : x < (n : ℝ) := lt_of_not_ge hnx
      simp only [primeCutError, primePrefixLog, primeExpTail, hp, hnx, hxn,
        and_false, and_self, if_true, if_false, sub_zero, zero_add]
      rw [abs_of_nonneg hpow0]
      have hr : (n : ℝ) ^ (-1 - 1 / Real.log x) =
          (n : ℝ) ^ (-1 / Real.log x) / n := by
        rw [show -1 - 1 / Real.log x = -1 / Real.log x - 1 by ring,
          Real.rpow_sub hn0, Real.rpow_one]
      exact hr.ge
  · simp [primeCutError, primePrefixLog, primeExpTail, hp]

theorem primeCutError_sum {x : ℝ} (hx : 2 ≤ x) :
    Summable (primeCutError x) ∧ (∑' n : ℕ, primeCutError x n) ≤ 44 := by
  rcases primePrefixLog_sum hx with ⟨hpSum, hpLe⟩
  have htSum := summable_primeExpTail hx
  have htLe := tsum_primeExpTail_le hx
  have hmajor := hpSum.add htSum
  have hsum := hmajor.of_nonneg_of_le (primeCutError_nonneg x)
    (primeCutError_le_prefix_add_tail hx)
  refine ⟨hsum, ?_⟩
  have hh := hsum.tsum_le_tsum (primeCutError_le_prefix_add_tail hx) hmajor
  rw [Summable.tsum_add hpSum htSum] at hh
  linarith

/-- The open/closed block indicator is exactly the difference of two cuts. -/
theorem primeWeightError_le_cut_add {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    primeWeightError a b n ≤ primeCutError a n + primeCutError b n := by
  by_cases hp : n.Prime
  · have hcut : (if a < (n : ℝ) ∧ (n : ℝ) ≤ b then (1 : ℝ) else 0) =
        (if (n : ℝ) ≤ b then 1 else 0) - (if (n : ℝ) ≤ a then 1 else 0) := by
      by_cases hna : (n : ℝ) ≤ a
      · have hnb := hna.trans hab
        simp [hna, hnb, not_lt.mpr hna]
      · have han : a < (n : ℝ) := lt_of_not_ge hna
        by_cases hnb : (n : ℝ) ≤ b <;> simp [hna, han, hnb]
    simp only [primeWeightError, primeCutError, if_pos hp, powerWeight, hcut]
    have he : (n : ℝ) ^ (-1 / Real.log b) - (n : ℝ) ^ (-1 / Real.log a) -
        ((if (n : ℝ) ≤ b then (1 : ℝ) else 0) -
          (if (n : ℝ) ≤ a then 1 else 0)) =
        ((n : ℝ) ^ (-1 / Real.log b) - (if (n : ℝ) ≤ b then 1 else 0)) -
          ((n : ℝ) ^ (-1 / Real.log a) - (if (n : ℝ) ≤ a then 1 else 0)) := by ring
    rw [he]
    apply le_trans (div_le_div_of_nonneg_right
      (show |((n : ℝ) ^ (-1 / Real.log b) - (if (n : ℝ) ≤ b then 1 else 0)) -
          ((n : ℝ) ^ (-1 / Real.log a) - (if (n : ℝ) ≤ a then 1 else 0))| ≤
        |(n : ℝ) ^ (-1 / Real.log b) - (if (n : ℝ) ≤ b then 1 else 0)| +
          |(n : ℝ) ^ (-1 / Real.log a) - (if (n : ℝ) ≤ a then 1 else 0)| by
        simpa only [Real.norm_eq_abs] using norm_sub_le
          ((n : ℝ) ^ (-1 / Real.log b) - (if (n : ℝ) ≤ b then 1 else 0))
          ((n : ℝ) ^ (-1 / Real.log a) - (if (n : ℝ) ≤ a then 1 else 0)))
      (Nat.cast_nonneg n))
    rw [add_div]
    exact le_of_eq (add_comm _ _)
  · simp [primeWeightError, primeCutError, hp]

/-- The absolute horizontal weight error, without an additional analytic assumption. -/
theorem prime_powers_weight_error : primePowersWeightError := by
  refine ⟨88, by norm_num, ?_⟩
  intro a b ha hab
  rcases primeCutError_sum ha with ⟨haSum, haLe⟩
  rcases primeCutError_sum (ha.trans hab) with ⟨hbSum, hbLe⟩
  have hmajor := haSum.add hbSum
  have hnonneg : ∀ n, 0 ≤ primeWeightError a b n := by
    intro n
    dsimp [primeWeightError]
    split_ifs <;> positivity
  have hsum := hmajor.of_nonneg_of_le hnonneg (primeWeightError_le_cut_add hab)
  refine ⟨hsum, ?_⟩
  have hh := hsum.tsum_le_tsum (primeWeightError_le_cut_add hab) hmajor
  rw [Summable.tsum_add haSum hbSum] at hh
  linarith

#print axioms primeLogMass_le
#print axioms hasDerivAt_primeTailKernel
#print axioms primeExpTail_interval_le
#print axioms summable_primeExpTail
#print axioms tsum_primeExpTail_le
#print axioms primeCutError_sum
#print axioms prime_powers_weight_error

end LambertDigits.Primes.SiegelWalfisz
