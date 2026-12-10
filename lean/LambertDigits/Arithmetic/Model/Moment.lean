import LambertDigits.Arithmetic.Model.Assumptions
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The uniform elementary moment (3.32)

It is uniform over the entire
set `A` of allowed primes and uses every real `1 < z < 2`.

The finite Euler-product method permits prime-dependent weights and the
full range `1 < z < 2`, without a restriction to `z ≤ 3/2`.  No Mertens theorem or infinite Euler product is needed.
-/

noncomputable section
open Finset Real
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

/-- A multiplicative profile whose prime-power weight may depend on the prime. -/
def momentProfileAF (W : ℕ → ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod W, by simp⟩

theorem momentProfileAF_apply {W : ℕ → ℕ → ℝ} {n : ℕ} (hn : n ≠ 0) :
    momentProfileAF W n = n.factorization.prod W := by
  simp [momentProfileAF, hn]

theorem momentProfileAF_one (W : ℕ → ℕ → ℝ) : momentProfileAF W 1 = 1 := by
  simp [momentProfileAF]

theorem momentProfileAF_isMultiplicative (W : ℕ → ℕ → ℝ) :
    (momentProfileAF W).IsMultiplicative := by
  refine ⟨momentProfileAF_one W, ?_⟩
  intro m n hcop
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [momentProfileAF_apply (Nat.mul_ne_zero hm hn), momentProfileAF_apply hm,
    momentProfileAF_apply hn, Nat.factorization_mul hm hn,
    Finsupp.prod_add_index_of_disjoint]
  simpa only [Nat.support_factorization] using hcop.disjoint_primeFactors

theorem momentProfileAF_nonneg (W : ℕ → ℕ → ℝ) (hW : ∀ p v, 0 ≤ W p v) (n : ℕ) :
    0 ≤ momentProfileAF W n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [momentProfileAF_apply hn]
  exact prod_nonneg (fun p hp => hW p _)

theorem momentProfileAF_prime_pow (W : ℕ → ℕ → ℝ) (hW0 : ∀ p, W p 0 = 1)
    {p : ℕ} (hp : p.Prime) (v : ℕ) : momentProfileAF W (p ^ v) = W p v := by
  rw [momentProfileAF_apply (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  exact Finsupp.prod_single_index (hW0 p)

/-- Reciprocal mass of an arithmetic function. -/
def momentReciprocalAF (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n / (n : ℝ), by simp⟩

theorem momentReciprocalAF_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    momentReciprocalAF f n = f n / (n : ℝ) := rfl

theorem momentReciprocalAF_isMultiplicative {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) : (momentReciprocalAF f).IsMultiplicative := by
  refine ⟨by simp [momentReciprocalAF, hf.map_one], ?_⟩
  intro m n hcop
  simp only [momentReciprocalAF_apply, hf.map_mul_of_coprime hcop, Nat.cast_mul]
  exact (div_mul_div_comm (f m) (m : ℝ) (f n) (n : ℝ)).symm

theorem momentReciprocalAF_nonneg {f : ArithmeticFunction ℝ}
    (hf : ∀ n, 0 ≤ f n) (n : ℕ) : 0 ≤ momentReciprocalAF f n :=
  div_nonneg (hf n) (Nat.cast_nonneg n)

/-- A finite Euler-product identity over the divisors of a single positive integer. -/
theorem moment_divisor_product {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, f d) =
      ∏ p ∈ n.primeFactors, ∑ v ∈ range (n.factorization p + 1), f (p ^ v) := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply]
  have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  rw [(hf.mul hz).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  apply prod_congr rfl
  intro p hp
  rw [ArithmeticFunction.coe_mul_zeta_apply,
    Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]

/-- The nonnegative local divisor coefficients: `1` at exponent zero and
`(z-1) z^(a-1)` at positive exponent `a`. -/
def momentIncrement (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | a + 1 => z ^ (a + 1) - z ^ a

theorem momentIncrement_nonneg {z : ℝ} (hz : 1 ≤ z) (a : ℕ) :
    0 ≤ momentIncrement z a := by
  cases a with
  | zero => norm_num [momentIncrement]
  | succ a =>
      simp only [momentIncrement, pow_succ]
      have hh := mul_le_mul_of_nonneg_left hz (pow_nonneg (by linarith) a)
      linarith

theorem momentIncrement_eq (z : ℝ) (a : ℕ) :
    momentIncrement z (a + 1) = (z - 1) * z ^ a := by
  simp only [momentIncrement, pow_succ]
  ring

theorem sum_momentIncrement (z : ℝ) (a : ℕ) :
    (∑ v ∈ range (a + 1), momentIncrement z v) = z ^ a := by
  induction a with
  | zero => simp [momentIncrement]
  | succ a ih =>
      rw [sum_range_succ, ih]
      simp only [momentIncrement]
      ring

/-- A forbidden prime has local base one, hence zero positive divisor coefficients. -/
def momentLocalBase (A : Set ℕ) (z : ℝ) (p : ℕ) : ℝ := if p ∈ A then z else 1

theorem momentLocalBase_ge_one (A : Set ℕ) {z : ℝ} (hz : 1 ≤ z) (p : ℕ) :
    1 ≤ momentLocalBase A z p := by
  unfold momentLocalBase
  split_ifs <;> linarith

/-- The literal power of the restricted `Ω` equals its prime-dependent profile. -/
theorem moment_power_profile_eq (A : Set ℕ) (z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    z ^ OmegaIn A n = momentProfileAF (fun p v => momentLocalBase A z p ^ v) n := by
  rw [momentProfileAF_apply hn]
  simp only [OmegaIn, Finsupp.prod, Nat.support_factorization]
  rw [← prod_pow_eq_pow_sum, prod_filter]
  apply prod_congr rfl
  intro p hp
  by_cases hA : p ∈ A <;> simp [momentLocalBase, hA]

/-- Exact divisor expansion, before any upper bound or averaging. -/
theorem moment_divisor_expansion (A : Set ℕ) (z : ℝ) :
    momentProfileAF (fun p v => momentLocalBase A z p ^ v) =
      momentProfileAF (fun p v => momentIncrement (momentLocalBase A z p) v) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [ArithmeticFunction.coe_mul_zeta_apply,
    moment_divisor_product (momentProfileAF_isMultiplicative _) hn,
    momentProfileAF_apply hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  apply prod_congr rfl
  intro p hp
  simp_rw [momentProfileAF_prime_pow
    (fun p v => momentIncrement (momentLocalBase A z p) v) (fun _ => rfl)
    (Nat.prime_of_mem_primeFactors hp)]
  exact (sum_momentIncrement (momentLocalBase A z p) (n.factorization p)).symm

/-- A purely finite geometric-series upper bound. -/
theorem moment_geometric_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (V : ℕ) :
    (∑ a ∈ range V, r ^ a) ≤ 1 / (1 - r) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 - r)).mpr
  have hg := geom_sum_mul_neg r V
  have hp := pow_nonneg hr0 V
  linarith

/-- The finite local Euler factor is bounded by the full rational factor.
This is valid throughout `1 ≤ z < 2`, including at the prime two. -/
theorem moment_local_rational_bound {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2)
    {p : ℕ} (hp : p.Prime) (V : ℕ) :
    (∑ a ∈ range V, momentIncrement z a / (p : ℝ) ^ a) ≤
      1 + (z - 1) / ((p : ℝ) - z) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hden : 0 < (p : ℝ) - z := by linarith
  have hzm : 0 ≤ z - 1 := sub_nonneg.mpr hz1
  have hr0 : 0 ≤ z / (p : ℝ) := div_nonneg (by linarith) hp0.le
  have hr1 : z / (p : ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
  cases V with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ V =>
      have heval (a : ℕ) : momentIncrement z (a + 1) / (p : ℝ) ^ (a + 1) =
          ((z - 1) / (p : ℝ)) * (z / (p : ℝ)) ^ a := by
        rw [momentIncrement_eq, div_pow, pow_succ]
        field_simp
      rw [sum_range_succ']
      simp_rw [heval]
      simp only [momentIncrement, pow_zero, div_one]
      rw [← mul_sum]
      have hmul := mul_le_mul_of_nonneg_left (moment_geometric_sum_le hr0 hr1 V)
        (div_nonneg (sub_nonneg.mpr hz1) hp0.le)
      calc
        _ ≤ ((z - 1) / (p : ℝ)) * (1 / (1 - z / (p : ℝ))) + 1 := by linarith
        _ = 1 + (z - 1) / ((p : ℝ) - z) := by
          field_simp
          ring

/-- Explicit summable error; it depends only on `z`, never on `A` or the cutoff. -/
def momentError (z : ℝ) : ℝ := z * (z - 1) / (1 - z / 2)

theorem momentError_nonneg {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2) :
    0 ≤ momentError z := by
  unfold momentError
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- The rational local factor retains the exact linear coefficient `z-1`. -/
theorem moment_local_exponential_bound {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2)
    {p : ℕ} (hp : p.Prime) (V : ℕ) :
    (∑ a ∈ range V, momentIncrement z a / (p : ℝ) ^ a) ≤
      exp ((z - 1) / (p : ℝ) + momentError z / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hz0 : 0 ≤ z := by linarith
  have ha : 0 < 1 - z / 2 := by linarith
  have hd : 0 < (p : ℝ) - z := by linarith
  have hzm : 0 ≤ z - 1 := sub_nonneg.mpr hz1
  have hcomp : (1 - z / 2) * (p : ℝ) ≤ (p : ℝ) - z := by
    have hh := mul_le_mul_of_nonneg_left hp2 hz0
    nlinarith
  have hrec : 1 / ((p : ℝ) - z) ≤ 1 / ((1 - z / 2) * (p : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos ha hp0) hcomp
  have htail := mul_le_mul_of_nonneg_left hrec
    (show 0 ≤ z * (z - 1) / (p : ℝ) by positivity)
  have htail' : z * (z - 1) / ((p : ℝ) * ((p : ℝ) - z)) ≤
      momentError z / (p : ℝ) ^ 2 := by
    calc
      _ = z * (z - 1) / (p : ℝ) * (1 / ((p : ℝ) - z)) := by
        field_simp
      _ ≤ z * (z - 1) / (p : ℝ) * (1 / ((1 - z / 2) * (p : ℝ))) := htail
      _ = momentError z / (p : ℝ) ^ 2 := by
        unfold momentError
        field_simp
  have hid : (z - 1) / ((p : ℝ) - z) =
      (z - 1) / (p : ℝ) + z * (z - 1) / ((p : ℝ) * ((p : ℝ) - z)) := by
    field_simp
    ring
  calc
    _ ≤ 1 + (z - 1) / ((p : ℝ) - z) := moment_local_rational_bound hz1 hz2 hp V
    _ ≤ 1 + ((z - 1) / (p : ℝ) + momentError z / (p : ℝ) ^ 2) := by
      rw [hid]
      linarith
    _ ≤ _ := by
      have hh := add_one_le_exp ((z - 1) / (p : ℝ) + momentError z / (p : ℝ) ^ 2)
      linarith

end LambertDigits.Arithmetic.Model

namespace LambertDigits.Arithmetic.Model

private theorem moment_inv_square_step (k : ℕ) :
    (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
      1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  calc
    _ ≤ 1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
      apply one_div_le_one_div_of_le (mul_pos hk1 hk2)
      push_cast
      nlinarith
    _ = _ := by
      field_simp
      push_cast
      ring

private theorem moment_sum_inv_squares_shift_le (K : ℕ) :
    (∑ k ∈ range K, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) ≤
      1 - 1 / ((K + 1 : ℕ) : ℝ) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [sum_range_succ]
      have hh := moment_inv_square_step K
      have hsum := add_le_add ih hh
      simp only [Nat.add_assoc, Nat.reduceAdd] at hsum ⊢
      linarith

/-- The local quadratic remainders have a bound independent of the prime set.
This uses only a finite telescoping comparison, not the Basel sum. -/
theorem moment_sum_inv_squares_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 := by
  let K := P.sup id
  let Q := P.image (fun p => p - 2)
  have hQ : Q ⊆ range (K + 1) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hpK : p ≤ K := le_sup (f := id) hp
    exact mem_range.mpr (by omega)
  have heq : (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) =
      ∑ q ∈ Q, (1 : ℝ) / ((q + 2 : ℕ) : ℝ) ^ 2 := by
    dsimp only [Q]
    rw [sum_image]
    · apply sum_congr rfl
      intro p hp
      rw [Nat.sub_add_cancel (hP p hp)]
    · intro p hp q hq heq
      have hp2 := hP p hp
      have hq2 := hP q hq
      dsimp only at heq
      omega
  rw [heq]
  have hs := sum_le_sum_of_subset_of_nonneg hQ (by
    intro q hq hn
    positivity : ∀ q ∈ range (K + 1), q ∉ Q → 0 ≤ (1 : ℝ) / ((q + 2 : ℕ) : ℝ) ^ 2)
  have ht := moment_sum_inv_squares_shift_le (K + 1)
  have hp : (0 : ℝ) ≤ 1 / ((K + 1 + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- The reciprocal divisor coefficients are bounded by a finite Euler product
with exactly the first-order prime reciprocal sum occurring in (3.32). -/
theorem moment_reciprocal_prefix_le (A : Set ℕ) {z : ℝ}
    (hz1 : 1 ≤ z) (hz2 : z < 2) (N : ℕ) :
    (∑ d ∈ Ioc 0 N,
      momentProfileAF (fun p a => momentIncrement (momentLocalBase A z p) a) d / (d : ℝ)) ≤
      exp ((z - 1) * ∑ p ∈ N.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ + momentError z) := by
  let U : ℕ → ℕ → ℝ := fun p a => momentIncrement (momentLocalBase A z p) a
  let f := momentReciprocalAF (momentProfileAF U)
  have hU : ∀ p a, 0 ≤ U p a := fun p a =>
    momentIncrement_nonneg (momentLocalBase_ge_one A hz1 p) a
  have hU0 : ∀ p, U p 0 = 1 := fun _ => rfl
  have hf : ∀ n, 0 ≤ f n := momentReciprocalAF_nonneg (momentProfileAF_nonneg U hU)
  have hmult : f.IsMultiplicative :=
    momentReciprocalAF_isMultiplicative (momentProfileAF_isMultiplicative U)
  have hsub : Ioc 0 N ⊆ N.factorial.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr
      ⟨Nat.dvd_factorial (mem_Ioc.mp hd).1 (mem_Ioc.mp hd).2, Nat.factorial_ne_zero N⟩
  have hstart : (∑ d ∈ Ioc 0 N, momentProfileAF U d / (d : ℝ)) ≤
      ∑ d ∈ N.factorial.divisors, f d :=
    sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hf d)
  rw [moment_divisor_product hmult (Nat.factorial_ne_zero N)] at hstart
  have hprod : (∏ p ∈ N.factorial.primeFactors,
      ∑ a ∈ range (N.factorial.factorization p + 1), f (p ^ a)) ≤
      ∏ p ∈ N.factorial.primeFactors,
        if p ∈ A then exp ((z - 1) / (p : ℝ) + momentError z / (p : ℝ) ^ 2) else 1 := by
    apply prod_le_prod₀
    · intro p hp
      exact sum_nonneg (fun a _ => hf _)
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      simp only [f, momentReciprocalAF_apply, momentProfileAF_prime_pow U hU0 hpp,
        Nat.cast_pow]
      by_cases hA : p ∈ A
      · simpa only [U, momentLocalBase, if_pos hA] using
          moment_local_exponential_bound hz1 hz2 hpp (N.factorial.factorization p + 1)
      · have hh := moment_local_rational_bound (z := (1 : ℝ)) (by norm_num) (by norm_num)
          hpp (N.factorial.factorization p + 1)
        simpa [U, momentLocalBase, hA] using hh
  let P := N.factorial.primeFactors.filter (fun p => p ∈ A)
  have hprimes : P ⊆ N.primesLE.filter (fun p => p ∈ A) := by
    intro p hp
    have hh := mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hh.1
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨hpp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hh.1), hpp⟩, hh.2⟩
  have hsum : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ N.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ := by
    simp only [one_div]
    exact sum_le_sum_of_subset_of_nonneg hprimes
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hsq := moment_sum_inv_squares_le_one P
    (fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le)
  calc
    _ ≤ ∏ p ∈ N.factorial.primeFactors,
        if p ∈ A then exp ((z - 1) / (p : ℝ) + momentError z / (p : ℝ) ^ 2) else 1 :=
      hstart.trans hprod
    _ = ∏ p ∈ P, exp ((z - 1) / (p : ℝ) + momentError z / (p : ℝ) ^ 2) := by
      dsimp only [P]
      rw [prod_filter]
    _ = exp ((z - 1) * (∑ p ∈ P, 1 / (p : ℝ)) +
        momentError z * (∑ p ∈ P, 1 / (p : ℝ) ^ 2)) := by
      rw [← exp_sum]
      congr 1
      rw [sum_add_distrib, mul_sum, mul_sum]
      apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro p hp <;> ring
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hz1)
      have ht := mul_le_mul_of_nonneg_left hsq (momentError_nonneg hz1 hz2)
      linarith

/-- The full natural-cutoff moment after counting multiples of every divisor. -/
theorem moment_prefix_nat_le (A : Set ℕ) {z : ℝ}
    (hz1 : 1 ≤ z) (hz2 : z < 2) (N : ℕ) :
    (∑ n ∈ Icc 1 N, z ^ OmegaIn A n) ≤
      (N : ℝ) * exp ((z - 1) *
        ∑ p ∈ N.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ + momentError z) := by
  have hi : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hi]
  have hprofile : (∑ n ∈ Ioc 0 N, z ^ OmegaIn A n) =
      ∑ n ∈ Ioc 0 N, momentProfileAF (fun p a => momentLocalBase A z p ^ a) n := by
    apply sum_congr rfl
    intro n hn
    exact moment_power_profile_eq A z (ne_of_gt (mem_Ioc.mp hn).1)
  rw [hprofile, moment_divisor_expansion, ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  have hinc : ∀ p a, 0 ≤ momentIncrement (momentLocalBase A z p) a :=
    fun p a => momentIncrement_nonneg (momentLocalBase_ge_one A hz1 p) a
  have hrec := moment_reciprocal_prefix_le A hz1 hz2 N
  calc
    _ ≤ ∑ d ∈ Ioc 0 N,
        momentProfileAF (fun p a => momentIncrement (momentLocalBase A z p) a) d *
          ((N : ℝ) / (d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (momentProfileAF_nonneg _ hinc d)
    _ = (N : ℝ) * (∑ d ∈ Ioc 0 N,
        momentProfileAF (fun p a => momentIncrement (momentLocalBase A z p) a) d / (d : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg N)

/-- Equation (3.32), with the explicit admissible constant
`C(z) = exp (z (z-1)/(1-z/2))`, uniformly in every set of primes and every
real cutoff `v ≥ 2`.  No named assumption is used. -/
theorem moment332 : Moment332 := by
  intro z hz1 hz2
  refine ⟨exp (momentError z), exp_pos _, ?_⟩
  intro A v hv
  have hv0 : 0 ≤ v := by linarith
  have hfloor := Nat.floor_le hv0
  have hnat := moment_prefix_nat_le A hz1.le hz2 ⌊v⌋₊
  calc
    _ ≤ (⌊v⌋₊ : ℝ) * exp ((z - 1) *
        ∑ p ∈ (⌊v⌋₊).primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ + momentError z) := hnat
    _ = exp (momentError z) * (⌊v⌋₊ : ℝ) * exp ((z - 1) *
        ∑ p ∈ (⌊v⌋₊).primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹) := by
      rw [exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfloor (exp_pos _).le) (exp_pos _).le

#print axioms LambertDigits.Arithmetic.Model.moment_divisor_expansion
#print axioms LambertDigits.Arithmetic.Model.moment_prefix_nat_le
#print axioms LambertDigits.Arithmetic.Model.moment332

end LambertDigits.Arithmetic.Model
