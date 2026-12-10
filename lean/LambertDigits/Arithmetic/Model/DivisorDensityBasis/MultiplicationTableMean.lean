import LambertDigits.Digits.Foundation.Vendored.Prime.MertensSecond
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A weighted mean estimate for the multiplication-table argument

Only the weight `w = 3/4` is needed. The proof first bounds the reciprocal
sum by an Euler product, and then applies the elementary von-Mangoldt
identity and Chebyshev's bound. No asymptotic mean-value theorem is assumed.
-/

open Finset Filter
open ArithmeticFunction
open PrimeGapNormality.Prime

namespace LambertDigits.Averages.Ordinary

noncomputable section

/-- The completely multiplicative weight used for the lower Rankin bound. -/
def omegaWeight (n : ℕ) : ℝ := (3 / 4 : ℝ) ^ cardFactors n

@[simp] theorem omegaWeight_one : omegaWeight 1 = 1 := by
  simp [omegaWeight]

/-- The weight is nonnegative on all natural arguments. -/
theorem omegaWeight_nonneg (n : ℕ) : 0 ≤ omegaWeight n := by
  exact pow_nonneg (by norm_num) _

/-- The weight never exceeds one. -/
theorem omegaWeight_le_one (n : ℕ) : omegaWeight n ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Complete multiplicativity holds on positive arguments. -/
theorem omegaWeight_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    omegaWeight (m * n) = omegaWeight m * omegaWeight n := by
  simp [omegaWeight, cardFactors_mul hm hn, pow_add]

/-- Passing to a positive divisor can only increase the weight. -/
theorem omegaWeight_le_of_dvd {d n : ℕ} (hn : n ≠ 0) (hdn : d ∣ n) :
    omegaWeight n ≤ omegaWeight d := by
  obtain ⟨m, rfl⟩ := hdn
  have hd : d ≠ 0 := left_ne_zero_of_mul hn
  have hm : m ≠ 0 := right_ne_zero_of_mul hn
  rw [omegaWeight_mul hd hm]
  simpa using mul_le_mul_of_nonneg_left (omegaWeight_le_one m) (omegaWeight_nonneg d)

/-- The reciprocal weight is a monoid homomorphism, including at zero. -/
def omegaReciprocalHom : ℕ →* ℝ where
  toFun n := omegaWeight n / n
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [omegaWeight_mul hm hn, Nat.cast_mul, div_mul_div_comm]

/-- The finite Euler product for the reciprocal weight. -/
def omegaEulerProduct (D : ℕ) : ℝ :=
  ∏ p ∈ D.primesLE, (1 - (3 / 4 : ℝ) / p)⁻¹

private theorem omegaReciprocalHom_prime_norm_lt_one {p : ℕ} (hp : p.Prime) :
    ‖omegaReciprocalHom p‖ < 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  change ‖omegaWeight p / (p : ℝ)‖ < 1
  rw [omegaWeight, cardFactors_apply_prime hp, pow_one, Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num) hp0)]
  exact (div_lt_one hp0).mpr (by linarith)

private theorem mem_factoredNumbers_of_mem_Icc {D n : ℕ} (hn : n ∈ Icc 1 D) :
    n ∈ Nat.factoredNumbers D.primesLE := by
  rw [Nat.mem_factoredNumbers']
  intro p hp hpn
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn0 hpn).trans (mem_Icc.mp hn).2, hp⟩

/-- The reciprocal sum is bounded by its complete finite-prime Euler product. -/
theorem sum_omegaWeight_div_le_eulerProduct (D : ℕ) :
    (∑ n ∈ Icc 1 D, omegaWeight n / n) ≤ omegaEulerProduct D := by
  have hgeom :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := omegaReciprocalHom) (fun hp => omegaReciprocalHom_prime_norm_lt_one hp)
      D.primesLE
  have hfilter : {p ∈ D.primesLE | p.Prime} = D.primesLE :=
    filter_true_of_mem fun p hp => (Nat.mem_primesLE.mp hp).2
  have hprod : (∏ p ∈ D.primesLE with p.Prime, (1 - omegaReciprocalHom p)⁻¹) =
      omegaEulerProduct D := by
    rw [hfilter, omegaEulerProduct]
    apply prod_congr rfl
    intro p hp
    simp [omegaReciprocalHom, omegaWeight,
      cardFactors_apply_prime (Nat.mem_primesLE.mp hp).2]
  have hhas : HasSum
      (fun n : Nat.factoredNumbers D.primesLE => omegaWeight n / (n : ℝ))
      (omegaEulerProduct D) := by
    change HasSum (fun n : Nat.factoredNumbers D.primesLE => omegaReciprocalHom n)
      (omegaEulerProduct D)
    rw [← hprod]
    exact hgeom.2
  let P : ℕ → Prop := fun n => n ∈ Nat.factoredNumbers D.primesLE
  let t := (Icc 1 D).subtype P
  have hbound : (∑ n ∈ t, omegaWeight n / (n : ℝ)) ≤ omegaEulerProduct D :=
    sum_le_hasSum t (fun n _ => div_nonneg (omegaWeight_nonneg n) (Nat.cast_nonneg _)) hhas
  have hmap : t.map (Function.Embedding.subtype P) = Icc 1 D :=
    subtype_map_of_mem fun n hn => mem_factoredNumbers_of_mem_Icc hn
  simpa only [← hmap, sum_map, Function.Embedding.coe_subtype] using hbound

/-- An absolute convergent bound for reciprocal squares. -/
def reciprocalSquareBudget : ℝ := ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹

theorem reciprocalSquareBudget_nonneg : 0 ≤ reciprocalSquareBudget := by
  exact tsum_nonneg fun n => inv_nonneg.mpr (sq_nonneg _)

private theorem sum_prime_inv_sq_le (D : ℕ) :
    (∑ p ∈ D.primesLE, ((p : ℝ) ^ 2)⁻¹) ≤ reciprocalSquareBudget := by
  exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).sum_le_tsum
    D.primesLE (fun _ _ => inv_nonneg.mpr (sq_nonneg _))

private theorem neg_log_one_sub_le {x : ℝ} (_hx0 : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : 0 < 1 - x := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hid : (1 - x)⁻¹ - 1 - x = x ^ 2 / (1 - x) := by
    field_simp
    ring
  have hfrac : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg x]
  rw [← hid] at hfrac
  linarith

/-- The Euler product has the expected exponential bound in reciprocal-prime mass. -/
theorem omegaEulerProduct_le_exp (D : ℕ) :
    omegaEulerProduct D ≤
      Real.exp ((3 / 4 : ℝ) * mertensPrimeReciprocalSum D + 2 * reciprocalSquareBudget) := by
  have hlocal : ∀ p ∈ D.primesLE,
      -Real.log (1 - (3 / 4 : ℝ) / p) ≤
        (3 / 4 : ℝ) * (p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hhalf : (3 / 4 : ℝ) / p ≤ 1 / 2 := by
      rw [div_le_iff₀ hp0]
      linarith
    have hinv : (3 / 4 : ℝ) / p ≤ (p : ℝ)⁻¹ := by
      rw [← one_div, div_le_div_iff_of_pos_right hp0]
      norm_num
    have hsq : ((3 / 4 : ℝ) / p) ^ 2 ≤ ((p : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    have h := neg_log_one_sub_le (by positivity) hhalf
    simp only [div_eq_mul_inv, inv_pow] at hsq h ⊢
    linarith
  apply Real.le_exp_of_log_le
  calc
    Real.log (omegaEulerProduct D) =
        ∑ p ∈ D.primesLE, -Real.log (1 - (3 / 4 : ℝ) / p) := by
      rw [omegaEulerProduct, Real.log_prod]
      · simp only [Real.log_inv]
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        have hlt : (3 / 4 : ℝ) / p < 1 :=
          (div_lt_one (by linarith : (0 : ℝ) < p)).mpr (by linarith)
        exact inv_ne_zero (ne_of_gt (sub_pos.mpr hlt))
    _ ≤ (3 / 4 : ℝ) * mertensPrimeReciprocalSum D + 2 * reciprocalSquareBudget := by
      refine (sum_le_sum hlocal).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, mertensPrimeReciprocalSum]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sum_prime_inv_sq_le D) (by norm_num : (0 : ℝ) ≤ 2))

private theorem sum_Icc_filter_dvd_div (N d : ℕ) (hd : 0 < d) (F : ℕ → ℝ) :
    (∑ n ∈ (Icc 1 N).filter (fun n => d ∣ n), F (n / d)) =
      ∑ k ∈ Icc 1 (N / d), F k := by
  refine sum_nbij (fun n => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hdn⟩ := mem_filter.mp hn
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hdn) hd,
      Nat.div_le_div_right (mem_Icc.mp hn).2⟩
  · intro n hn m hm hnm
    have hdn := (mem_filter.mp hn).2
    have hdm := (mem_filter.mp hm).2
    dsimp only at hnm
    rw [← Nat.div_mul_cancel hdn, ← Nat.div_mul_cancel hdm, hnm]
  · intro k hk
    refine ⟨k * d, ?_, Nat.mul_div_cancel _ hd⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_left _ _⟩
    · exact Nat.mul_pos (mem_Icc.mp hk).1 hd
    · exact (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hk).2
  · intro n hn
    rfl

private theorem divisors_eq_filter_Icc_of_mem {n N : ℕ} (hn : n ∈ Icc 1 N) :
    n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
  ext d
  rw [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · intro h
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn0,
      (Nat.le_of_dvd hn0 h.1).trans (mem_Icc.mp hn).2⟩, h.1⟩
  · intro h
    exact ⟨h.2, Nat.ne_of_gt (mem_Icc.mp hn).1⟩

/-- Chebyshev's estimate transfers the logarithmically weighted sum to its reciprocal sum. -/
theorem sum_omegaWeight_mul_log_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, omegaWeight n * Real.log n) ≤
      (Real.log 4 + 4) * N * (∑ n ∈ Icc 1 N, omegaWeight n / n) := by
  have hpoint : ∀ n ∈ Icc 1 N,
      omegaWeight n * Real.log n ≤
        ∑ d ∈ n.divisors, omegaWeight d * ArithmeticFunction.vonMangoldt (n / d) := by
    intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
    calc
      omegaWeight n * Real.log n =
          ∑ d ∈ n.divisors, omegaWeight n * ArithmeticFunction.vonMangoldt (n / d) := by
        rw [← mul_sum, Nat.sum_div_divisors, ArithmeticFunction.vonMangoldt_sum]
      _ ≤ ∑ d ∈ n.divisors, omegaWeight d * ArithmeticFunction.vonMangoldt (n / d) := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_right
          (omegaWeight_le_of_dvd hn0 (Nat.mem_divisors.mp hd).1) vonMangoldt_nonneg
  have hswap :
      (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, omegaWeight d * ArithmeticFunction.vonMangoldt (n / d)) =
        ∑ d ∈ Icc 1 N, omegaWeight d * ∑ k ∈ Icc 1 (N / d), ArithmeticFunction.vonMangoldt k := by
    calc
      (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, omegaWeight d * ArithmeticFunction.vonMangoldt (n / d)) =
          ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N,
            if d ∣ n then omegaWeight d * ArithmeticFunction.vonMangoldt (n / d) else 0 := by
        apply sum_congr rfl
        intro n hn
        rw [divisors_eq_filter_Icc_of_mem hn, sum_filter]
      _ = ∑ d ∈ Icc 1 N, omegaWeight d * ∑ k ∈ Icc 1 (N / d), ArithmeticFunction.vonMangoldt k := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d hd
        rw [← sum_filter, ← mul_sum, sum_Icc_filter_dvd_div N d (mem_Icc.mp hd).1]
  refine (sum_le_sum hpoint).trans ?_
  rw [hswap, mul_sum]
  apply sum_le_sum
  intro d hd
  have hpsi := Chebyshev.psi_le_const_mul_self (show 0 ≤ (N : ℝ) / d by positivity)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_div_eq_div] at hpsi
  have hsumle : (∑ k ∈ Icc 1 (N / d), ArithmeticFunction.vonMangoldt k) ≤
      ∑ k ∈ Icc 0 (N / d), ArithmeticFunction.vonMangoldt k :=
    sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hk).2⟩)
      (fun _ _ _ => vonMangoldt_nonneg)
  calc
    omegaWeight d * (∑ k ∈ Icc 1 (N / d), ArithmeticFunction.vonMangoldt k) ≤
        omegaWeight d * ((Real.log 4 + 4) * ((N : ℝ) / d)) :=
      mul_le_mul_of_nonneg_left (hsumle.trans hpsi) (omegaWeight_nonneg d)
    _ = (Real.log 4 + 4) * N * (omegaWeight d / d) := by ring

/-- Splitting at the square root removes the logarithmic weight. -/
theorem sum_omegaWeight_le_eulerProduct {D : ℕ} (hD : 2 ≤ D) :
    (∑ n ∈ Icc 1 D, omegaWeight n) ≤
      2 * (Real.log 4 + 5) * D / Real.log D * omegaEulerProduct D := by
  classical
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hsqrt : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.2 hD0
  have hpoint : ∀ n ∈ Icc 1 D,
      omegaWeight n ≤ (if (n : ℝ) ≤ Real.sqrt D then 1 else 0) +
        (2 / Real.log D) * (omegaWeight n * Real.log n) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hwnonneg := omegaWeight_nonneg n
    by_cases hsmall : (n : ℝ) ≤ Real.sqrt D
    · rw [if_pos hsmall]
      exact (omegaWeight_le_one n).trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hsmall, zero_add]
      have hhalf : Real.log (D : ℝ) / 2 ≤ Real.log n := by
        rw [← Real.log_sqrt hD0.le]
        exact Real.log_le_log hsqrt (le_of_not_ge hsmall)
      have hfac : 1 ≤ (2 / Real.log (D : ℝ)) * Real.log n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hfac (omegaWeight_nonneg n)
      nlinarith
  let small : Finset ℕ := (Icc 1 D).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt D)
  have hsmallcard : (small.card : ℝ) ≤ Real.sqrt D := by
    have hsub : small ⊆ Icc 1 ⌊Real.sqrt (D : ℝ)⌋₊ := by
      intro n hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,
        Nat.le_floor (mem_filter.mp hn).2⟩
    have hc : small.card ≤ ⌊Real.sqrt (D : ℝ)⌋₊ := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
    exact (show (small.card : ℝ) ≤ (⌊Real.sqrt (D : ℝ)⌋₊ : ℝ) by exact_mod_cast hc).trans
      (Nat.floor_le (Real.sqrt_nonneg _))
  have hsplit : (∑ n ∈ Icc 1 D, omegaWeight n) ≤
      Real.sqrt D + (2 / Real.log D) *
        (∑ n ∈ Icc 1 D, omegaWeight n * Real.log n) := by
    refine (sum_le_sum hpoint).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have heq : (∑ n ∈ Icc 1 D, if (n : ℝ) ≤ Real.sqrt D then (1 : ℝ) else 0) =
        small.card := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [heq]
    exact add_le_add hsmallcard le_rfl
  have hlogroot : Real.log (D : ℝ) ≤ 2 * Real.sqrt D := by
    have h := Real.log_le_sub_one_of_pos hsqrt
    rw [Real.log_sqrt hD0.le] at h
    linarith
  have hroot : Real.sqrt (D : ℝ) ≤ 2 * D / Real.log D := by
    rw [le_div_iff₀ hlog]
    nlinarith [Real.sq_sqrt hD0.le,
      mul_le_mul_of_nonneg_left hlogroot hsqrt.le]
  have hone : (1 : ℝ) ≤ ∑ n ∈ Icc 1 D, omegaWeight n / n := by
    have h := single_le_sum (f := fun n : ℕ => omegaWeight n / n)
      (fun n _ => div_nonneg (omegaWeight_nonneg n) (Nat.cast_nonneg _))
      (show 1 ∈ Icc 1 D from mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simpa using h
  have hE : 1 ≤ omegaEulerProduct D := hone.trans (sum_omegaWeight_div_le_eulerProduct D)
  have hC : 0 ≤ Real.log 4 + 4 := by positivity
  have hweighted := (sum_omegaWeight_mul_log_le D).trans
    (mul_le_mul_of_nonneg_left (sum_omegaWeight_div_le_eulerProduct D)
      (mul_nonneg hC hD0.le))
  calc
    (∑ n ∈ Icc 1 D, omegaWeight n) ≤
        Real.sqrt D + (2 / Real.log D) *
          ((Real.log 4 + 4) * D * omegaEulerProduct D) :=
      hsplit.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hweighted (by positivity)))
    _ ≤ 2 * D / Real.log D + (2 / Real.log D) *
          ((Real.log 4 + 4) * D * omegaEulerProduct D) := add_le_add hroot le_rfl
    _ ≤ 2 * D / Real.log D * omegaEulerProduct D + (2 / Real.log D) *
          ((Real.log 4 + 4) * D * omegaEulerProduct D) := by
      exact add_le_add (by simpa using
        mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * (D : ℝ) / Real.log D by positivity)) le_rfl
    _ = 2 * (Real.log 4 + 5) * D / Real.log D * omegaEulerProduct D := by ring

/-- A fixed positive constant for the weighted mean estimate. -/
def omegaMeanConstant : ℝ :=
  2 * (Real.log 4 + 5) * Real.exp (2 * reciprocalSquareBudget)

theorem omegaMeanConstant_pos : 0 < omegaMeanConstant := by
  unfold omegaMeanConstant
  positivity

/-- The mean estimate needed for the multiplication-table density. -/
theorem sum_omegaWeight_le_exp {D : ℕ} (hD : 2 ≤ D) :
    (∑ n ∈ Icc 1 D, omegaWeight n) ≤
      omegaMeanConstant * D * Real.exp ((3 / 4 : ℝ) * mertensPrimeReciprocalSum D) /
        Real.log D := by
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  calc
    (∑ n ∈ Icc 1 D, omegaWeight n) ≤
        2 * (Real.log 4 + 5) * D / Real.log D * omegaEulerProduct D :=
      sum_omegaWeight_le_eulerProduct hD
    _ ≤ 2 * (Real.log 4 + 5) * D / Real.log D *
        Real.exp ((3 / 4 : ℝ) * mertensPrimeReciprocalSum D + 2 * reciprocalSquareBudget) :=
      mul_le_mul_of_nonneg_left (omegaEulerProduct_le_exp D) (by positivity)
    _ = omegaMeanConstant * D * Real.exp ((3 / 4 : ℝ) * mertensPrimeReciprocalSum D) /
        Real.log D := by rw [Real.exp_add, omegaMeanConstant]; ring

end

end LambertDigits.Averages.Ordinary
