import LambertDigits.Primes.Shifted.PositiveConvolution
import LambertDigits.Rates.RankinProducts

/-! # The finite-prefix upper moment

`lem:ew`: a positive convolution and its exact geometric Euler
product bound the upper prime-factor moment on every actual prefix.
-/

noncomputable section
open Finset Real ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- The reciprocal divisor increment. -/
def reciprocalOmegaIncrement (z : ℝ) (T n : ℕ) : ℝ := omegaIncrement z T n / n

theorem reciprocalOmegaIncrement_one (z : ℝ) (T : ℕ) :
    reciprocalOmegaIncrement z T 1 = 1 := by simp [reciprocalOmegaIncrement]

theorem reciprocalOmegaIncrement_mul (z : ℝ) (T : ℕ) {m n : ℕ} (hmn : m.Coprime n) :
    reciprocalOmegaIncrement z T (m * n) =
      reciprocalOmegaIncrement z T m * reciprocalOmegaIncrement z T n := by
  simp only [reciprocalOmegaIncrement, (omegaIncrement_multiplicative z T).2 hmn,
    Nat.cast_mul, div_mul_div_comm]

/-- `lem:ew`: the full prime-power series of the positive increment.
-/
theorem hasSum_reciprocalOmegaIncrement_prime_pow {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2)
    (T : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => reciprocalOmegaIncrement z T (p ^ k))
      (if p ≤ T then LambertDigits.Rates.rankinLocalFactor z p else 1) := by
  let u : ℝ := if p ≤ T then z else 1
  have hu1 : 1 ≤ u := by dsimp [u]; split_ifs <;> linarith
  have hu2 : u < 2 := by dsimp [u]; split_ifs <;> linarith
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by positivity
  have hratio0 : 0 ≤ u / (p : ℝ) := div_nonneg (by linarith) hp0.le
  have hratio1 : u / (p : ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
  have heq (k : ℕ) : reciprocalOmegaIncrement z T (p ^ (k + 1)) =
      ((u - 1) / (p : ℝ)) * (u / (p : ℝ)) ^ k := by
    rw [reciprocalOmegaIncrement, omegaIncrement_prime_pow_succ z T hp]
    change ((u - 1) * u ^ k) / ((p ^ (k + 1) : ℕ) : ℝ) = _
    rw [Nat.cast_pow, pow_succ, div_pow]
    field_simp
  have hs : HasSum (fun k : ℕ => reciprocalOmegaIncrement z T (p ^ (k + 1)))
      (((u - 1) / (p : ℝ)) * (1 - u / (p : ℝ))⁻¹) := by
    simpa only [heq] using (hasSum_geometric_of_lt_one hratio0 hratio1).mul_left ((u - 1) / (p : ℝ))
  have hfull := HasSum.zero_add (f := fun k : ℕ => reciprocalOmegaIncrement z T (p ^ k)) hs
  simp only [pow_zero, reciprocalOmegaIncrement_one] at hfull
  have halg : 1 + ((u - 1) / (p : ℝ)) * (1 - u / (p : ℝ))⁻¹ =
      (1 - 1 / (p : ℝ)) / (1 - u / (p : ℝ)) := by
    apply (eq_div_iff (ne_of_gt (sub_pos.mpr hratio1))).mpr
    rw [add_mul, one_mul, mul_assoc,
      inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hratio1)), mul_one]
    ring
  rw [halg] at hfull
  convert hfull using 1
  dsimp [u]
  split_ifs
  · rfl
  · exact (div_self (ne_of_gt (sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))))).symm

theorem rankinLocalFactor_one_le {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2)
    {p : ℕ} (hp : p.Prime) : 1 ≤ LambertDigits.Rates.rankinLocalFactor z p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by positivity
  unfold LambertDigits.Rates.rankinLocalFactor
  apply (le_div_iff₀ (sub_pos.mpr ((div_lt_one hp0).mpr (by linarith)))).mpr
  have hh := div_le_div_of_nonneg_right hz1 hp0.le
  linarith

/-- `lem:ew`: the positive reciprocal increments have total mass at most the exact local product.
-/
theorem sum_reciprocalOmegaIncrement_le {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2)
    (T X : ℕ) :
    (∑ d ∈ Icc 1 X, reciprocalOmegaIncrement z T d) ≤ LambertDigits.Rates.rankinEulerProduct z T := by
  have hgeom := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (reciprocalOmegaIncrement_one z T) (fun {_ _} h => reciprocalOmegaIncrement_mul z T h)
    (fun {_} hp => (hasSum_reciprocalOmegaIncrement_prime_pow hz1 hz2 T hp).summable.norm) X.primesLE
  have hf : {p ∈ X.primesLE | p.Prime} = X.primesLE :=
    filter_true_of_mem fun p hp => Nat.prime_of_mem_primesLE hp
  have hprod : (∏ p ∈ X.primesLE with p.Prime,
      ∑' k : ℕ, reciprocalOmegaIncrement z T (p ^ k)) =
      ∏ p ∈ X.primesLE, if p ≤ T then LambertDigits.Rates.rankinLocalFactor z p else 1 := by
    rw [hf]
    exact prod_congr rfl fun p hp =>
      (hasSum_reciprocalOmegaIncrement_prime_pow hz1 hz2 T (Nat.prime_of_mem_primesLE hp)).tsum_eq
  have hhas : HasSum (fun n : Nat.factoredNumbers X.primesLE => reciprocalOmegaIncrement z T n)
      (∏ p ∈ X.primesLE, if p ≤ T then LambertDigits.Rates.rankinLocalFactor z p else 1) :=
    hprod ▸ hgeom.2
  let P : ℕ → Prop := fun n => n ∈ Nat.factoredNumbers X.primesLE
  let t := (Icc 1 X).subtype P
  have hbound : (∑ n ∈ t, reciprocalOmegaIncrement z T n) ≤
      ∏ p ∈ X.primesLE, if p ≤ T then LambertDigits.Rates.rankinLocalFactor z p else 1 :=
    sum_le_hasSum t (fun n _ => div_nonneg (omegaIncrement_nonneg hz1 T _)
      (Nat.cast_nonneg _)) hhas
  have hmap : t.map (Function.Embedding.subtype P) = Icc 1 X := by
    apply subtype_map_of_mem
    intro n hn
    change n ∈ Nat.factoredNumbers X.primesLE
    rw [Nat.mem_factoredNumbers']
    intro p hp hpn
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Icc.mp hn).1 hpn).trans
      (mem_Icc.mp hn).2, hp⟩
  have hbound' : (∑ n ∈ Icc 1 X, reciprocalOmegaIncrement z T n) ≤
      ∏ p ∈ X.primesLE, if p ≤ T then LambertDigits.Rates.rankinLocalFactor z p else 1 := by
    simpa only [← hmap, sum_map, Function.Embedding.coe_subtype] using hbound
  refine hbound'.trans ?_
  simp only [prod_ite, prod_const_one, mul_one, LambertDigits.Rates.rankinEulerProduct]
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    obtain ⟨hpX, hpT⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpT, Nat.prime_of_mem_primesLE hpX⟩
  · intro p hp
    exact (LambertDigits.Rates.rankinLocalFactor_pos hz2 (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).le
  · intro p hp hp'
    exact rankinLocalFactor_one_le hz1 hz2 (Nat.prime_of_mem_primesLE hp)

/-- `lem:ew`: the upper moment holds on every positive natural prefix.
-/
theorem truncatedOmegaWeight_upper_mean {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2)
    (T X : ℕ) :
    (∑ n ∈ Icc 1 X, truncatedOmegaWeight z T n) ≤
      (X : ℝ) * LambertDigits.Rates.rankinEulerProduct z T :=
  (truncatedOmegaWeight_upper_mean_reciprocal hz1 T X).trans
    (mul_le_mul_of_nonneg_left (sum_reciprocalOmegaIncrement_le hz1 hz2 T X) (Nat.cast_nonneg _))

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.hasSum_reciprocalOmegaIncrement_prime_pow
#print axioms LambertDigits.Primes.Shifted.sum_reciprocalOmegaIncrement_le
#print axioms LambertDigits.Primes.Shifted.truncatedOmegaWeight_upper_mean
