import LambertDigits.Rates.ChebyshevSharp
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Completely multiplicative Rankin weights

This generalizes the existing fixed `3/4` weight. Its mean estimate keeps
the sharp `log 4 + exp(-1)` constant in the Erdős divisor-density bound.
-/

noncomputable section
open Finset Real ArithmeticFunction

namespace LambertDigits.Rates

/-- A completely multiplicative weight with prime value `y`. -/
def factorWeight (y : ℝ) (n : ℕ) : ℝ := y ^ cardFactors n

@[simp] theorem factorWeight_one (y : ℝ) : factorWeight y 1 = 1 := by
  simp [factorWeight]

theorem factorWeight_nonneg {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ factorWeight y n := pow_nonneg hy _

theorem factorWeight_le_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    factorWeight y n ≤ 1 := pow_le_one₀ hy0 hy1

theorem factorWeight_mul (y : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    factorWeight y (m * n) = factorWeight y m * factorWeight y n := by
  simp [factorWeight, cardFactors_mul hm hn, pow_add]

theorem factorWeight_le_of_dvd {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    {d n : ℕ} (hn : n ≠ 0) (hdn : d ∣ n) :
    factorWeight y n ≤ factorWeight y d := by
  obtain ⟨m, rfl⟩ := hdn
  rw [factorWeight_mul y (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  simpa using mul_le_mul_of_nonneg_left (factorWeight_le_one hy0 hy1 m)
    (factorWeight_nonneg hy0 d)

def factorReciprocalHom (y : ℝ) : ℕ →* ℝ where
  toFun n := factorWeight y n / n
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [factorWeight_mul y hm hn, Nat.cast_mul, div_mul_div_comm]

/-- The finite geometric Euler product of the reciprocal factor weight. -/
def factorEulerProduct (y : ℝ) (D : ℕ) : ℝ :=
  ∏ p ∈ D.primesLE, (1 - y / (p : ℝ))⁻¹

theorem factorEulerProduct_pos {y : ℝ} (hy : y < 2) (D : ℕ) :
    0 < factorEulerProduct y D := by
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
  exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))

/-- The reciprocal sum is bounded by its convergent finite-prime Euler product. -/
theorem sum_factorWeight_div_le {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y < 2) (D : ℕ) :
    (∑ n ∈ Icc 1 D, factorWeight y n / n) ≤ factorEulerProduct y D := by
  have hprime {p : ℕ} (hp : p.Prime) : ‖factorReciprocalHom y p‖ < 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    change ‖factorWeight y p / (p : ℝ)‖ < 1
    rw [factorWeight, cardFactors_apply_prime hp, pow_one, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hy0 (Nat.cast_nonneg p))]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hgeom := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := factorReciprocalHom y) (fun hp => hprime hp) D.primesLE
  have hf : {p ∈ D.primesLE | p.Prime} = D.primesLE :=
    filter_true_of_mem fun p hp => Nat.prime_of_mem_primesLE hp
  have hprod : (∏ p ∈ D.primesLE with p.Prime, (1 - factorReciprocalHom y p)⁻¹) =
      factorEulerProduct y D := by
    rw [hf, factorEulerProduct]
    apply prod_congr rfl
    intro p hp
    simp [factorReciprocalHom, factorWeight, cardFactors_apply_prime (Nat.prime_of_mem_primesLE hp)]
  have hhas : HasSum
      (fun n : Nat.factoredNumbers D.primesLE => factorWeight y n / (n : ℝ))
      (factorEulerProduct y D) := by
    change HasSum (fun n : Nat.factoredNumbers D.primesLE => factorReciprocalHom y n) _
    rw [← hprod]
    exact hgeom.2
  let P : ℕ → Prop := fun n => n ∈ Nat.factoredNumbers D.primesLE
  let t := (Icc 1 D).subtype P
  have hbound : (∑ n ∈ t, factorWeight y n / (n : ℝ)) ≤ factorEulerProduct y D :=
    sum_le_hasSum t (fun n _ => div_nonneg (factorWeight_nonneg hy0 n) (Nat.cast_nonneg _)) hhas
  have hmap : t.map (Function.Embedding.subtype P) = Icc 1 D := by
    apply subtype_map_of_mem
    intro n hn
    change n ∈ Nat.factoredNumbers D.primesLE
    rw [Nat.mem_factoredNumbers']
    intro p hp hpn
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Icc.mp hn).1 hpn).trans
      (mem_Icc.mp hn).2, hp⟩
  simpa only [← hmap, sum_map, Function.Embedding.coe_subtype] using hbound

theorem sum_Icc_dvd_quotient (N d : ℕ) (hd : 0 < d) (F : ℕ → ℝ) :
    (∑ n ∈ (Icc 1 N).filter (fun n => d ∣ n), F (n / d)) =
      ∑ k ∈ Icc 1 (N / d), F k := by
  refine sum_nbij (fun n => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hdn⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 hdn) hd,
      Nat.div_le_div_right (mem_Icc.mp hn).2⟩
  · intro n hn m hm hnm
    have hdn := (mem_filter.mp hn).2
    have hdm := (mem_filter.mp hm).2
    dsimp only at hnm
    rw [← Nat.div_mul_cancel hdn, ← Nat.div_mul_cancel hdm, hnm]
  · intro k hk
    refine ⟨k * d, ?_, Nat.mul_div_cancel _ hd⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hk).1 hd,
      (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hk).2⟩, dvd_mul_left _ _⟩
  · intro n hn
    rfl

theorem divisors_eq_filter_Icc {n N : ℕ} (hn : n ∈ Icc 1 N) :
    n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
  ext d
  rw [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · intro h
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (mem_Icc.mp hn).1,
      (Nat.le_of_dvd (mem_Icc.mp hn).1 h.1).trans (mem_Icc.mp hn).2⟩, h.1⟩
  · intro h
    exact ⟨h.2, Nat.ne_of_gt (mem_Icc.mp hn).1⟩

/-- The logarithmically weighted sum uses the exact sharp Chebyshev constant. -/
theorem sum_factorWeight_mul_log_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) :
    (∑ n ∈ Icc 1 N, factorWeight y n * Real.log n) ≤
      Real.log 4 * N * (∑ n ∈ Icc 1 N, factorWeight y n / n) := by
  have hpoint : ∀ n ∈ Icc 1 N,
      factorWeight y n * Real.log n ≤
        ∑ d ∈ n.divisors, factorWeight y d * vonMangoldt (n / d) := by
    intro n hn
    calc
      factorWeight y n * Real.log n =
          ∑ d ∈ n.divisors, factorWeight y n * vonMangoldt (n / d) := by
        rw [← mul_sum, Nat.sum_div_divisors, vonMangoldt_sum]
      _ ≤ _ := sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
        (factorWeight_le_of_dvd hy0 hy1 (Nat.ne_of_gt (mem_Icc.mp hn).1)
          (Nat.mem_divisors.mp hd).1) vonMangoldt_nonneg
  have hswap :
      (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, factorWeight y d * vonMangoldt (n / d)) =
        ∑ d ∈ Icc 1 N, factorWeight y d * ∑ k ∈ Icc 1 (N / d), vonMangoldt k := by
    calc
      _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N,
          if d ∣ n then factorWeight y d * vonMangoldt (n / d) else 0 := by
        apply sum_congr rfl
        intro n hn
        rw [divisors_eq_filter_Icc hn, sum_filter]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d hd
        rw [← sum_filter, ← mul_sum, sum_Icc_dvd_quotient N d (mem_Icc.mp hd).1]
  refine (sum_le_sum hpoint).trans_eq hswap |>.trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hpsi := psi_nat_le_mul_log_four (N / d)
  rw [psi_nat_eq_sum] at hpsi
  have hfloor : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d :=
    Nat.cast_div_le
  calc
    factorWeight y d * (∑ k ∈ Icc 1 (N / d), vonMangoldt k) ≤
        factorWeight y d * (((N / d : ℕ) : ℝ) * Real.log 4) :=
      mul_le_mul_of_nonneg_left hpsi (factorWeight_nonneg hy0 d)
    _ ≤ factorWeight y d * (((N : ℝ) / d) * Real.log 4) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfloor
        (Real.log_nonneg (by norm_num))) (factorWeight_nonneg hy0 d)
    _ = _ := by ring

theorem log_le_div_exp_one {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_ne_zero 1), Real.log_exp] at h
  linarith

/-- Removing the logarithmic weight costs only `exp(-1)`. -/
theorem sum_factorWeight_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    {D : ℕ} (hD : 2 ≤ D) :
    (∑ n ∈ Icc 1 D, factorWeight y n) ≤
      (Real.log 4 + (Real.exp 1)⁻¹) * D / Real.log D * factorEulerProduct y D := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hl : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hsplit :
      (∑ n ∈ Icc 1 D, factorWeight y n) * Real.log D ≤
        (Real.log 4 + (Real.exp 1)⁻¹) * D * (∑ n ∈ Icc 1 D, factorWeight y n / n) := by
    have hrest : (∑ n ∈ Icc 1 D, factorWeight y n * Real.log ((D : ℝ) / n)) ≤
        (Real.exp 1)⁻¹ * D * (∑ n ∈ Icc 1 D, factorWeight y n / n) := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
      convert mul_le_mul_of_nonneg_left (log_le_div_exp_one (div_pos hD0 hn0))
        (factorWeight_nonneg hy0 n) using 1 <;> ring
    have hid : (∑ n ∈ Icc 1 D, factorWeight y n) * Real.log D =
        (∑ n ∈ Icc 1 D, factorWeight y n * Real.log n) +
          ∑ n ∈ Icc 1 D, factorWeight y n * Real.log ((D : ℝ) / n) := by
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro n hn
      rw [Real.log_div hD0.ne' (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Icc.mp hn).1))]
      ring
    rw [hid]
    nlinarith [sum_factorWeight_mul_log_le hy0 hy1 D]
  have hrecip := sum_factorWeight_div_le hy0 (by linarith : y < 2) D
  have hconst : 0 ≤ (Real.log 4 + (Real.exp 1)⁻¹) * (D : ℝ) := by positivity
  have hmain := hsplit.trans (mul_le_mul_of_nonneg_left hrecip hconst)
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  convert hmain using 1 <;> ring

/-- The reciprocal divisor sum over the upper half interval. -/
theorem octave_factorWeight_sum_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    {D : ℕ} (hD : 2 ≤ D) :
    (∑ d ∈ Ioc (D / 2) D, factorWeight y d / d) ≤
      (2 * (Real.log 4 + (Real.exp 1)⁻¹) / Real.log D) * factorEulerProduct y D := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hpoint : ∀ d ∈ Ioc (D / 2) D,
      factorWeight y d / d ≤ (2 / D) * factorWeight y d := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by have := (mem_Ioc.mp hd).1; omega)
    have hh : (D : ℝ) ≤ 2 * d := by exact_mod_cast (show D ≤ 2 * d by have := (mem_Ioc.mp hd).1; omega)
    have h := div_le_div_of_nonneg_left (factorWeight_nonneg hy0 d)
      (show 0 < (D : ℝ) / 2 by positivity) (show (D : ℝ) / 2 ≤ d by linarith)
    convert h using 1 <;> ring
  have hsub : (∑ d ∈ Ioc (D / 2) D, factorWeight y d) ≤
      ∑ d ∈ Icc 1 D, factorWeight y d := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hd).1; omega, (mem_Ioc.mp hd).2⟩
    · intro d hd hnot
      exact factorWeight_nonneg hy0 d
  calc
    _ ≤ (2 / D) * ∑ d ∈ Ioc (D / 2) D, factorWeight y d := by
      simpa only [mul_sum] using sum_le_sum hpoint
    _ ≤ (2 / D) * ∑ d ∈ Icc 1 D, factorWeight y d := by gcongr
    _ ≤ (2 / D) * ((Real.log 4 + (Real.exp 1)⁻¹) * D / Real.log D *
        factorEulerProduct y D) := mul_le_mul_of_nonneg_left
      (sum_factorWeight_le hy0 hy1 hD) (by positivity)
    _ = _ := by field_simp <;> ring

end LambertDigits.Rates
