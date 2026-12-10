import LambertDigits.Primes.Shifted.TruncatedOmega
import LambertDigits.Primes.Shifted.LogarithmicMean
import LambertDigits.Rates.RankinProducts

/-! # Exact finite Euler products for truncated prime-factor weights

This retains the full geometric local factors in `lem:ew`.
-/

noncomputable section
open Finset Real ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- The reciprocal truncated weight, made multiplicative also at zero. -/
def truncatedReciprocalHom (z : ℝ) (T : ℕ) : ℕ →* ℝ where
  toFun n := truncatedOmegaWeight z T n / n
  map_one' := by simp [truncatedOmegaWeight]
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [truncatedOmegaWeight_mul z T hm hn, Nat.cast_mul, div_mul_div_comm]

/-- The exact Euler product of the reciprocal truncated weight. -/
def truncatedEulerProduct (z : ℝ) (T X : ℕ) : ℝ :=
  ∏ p ∈ X.primesLE, (1 - (if p ≤ T then z else 1) / (p : ℝ))⁻¹

theorem truncatedReciprocalHom_prime (z : ℝ) (T : ℕ) {p : ℕ} (hp : p.Prime) :
    truncatedReciprocalHom z T p = (if p ≤ T then z else 1) / (p : ℝ) := by
  simp only [truncatedReciprocalHom, MonoidHom.coe_mk, OneHom.coe_mk,
    truncatedOmegaWeight, smallOmega_prime T hp]
  split_ifs <;> simp

/-- `lem:ew`: a reciprocal prefix is dominated by the full finite-prime product.
-/
theorem sum_truncatedOmegaWeight_div_le {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z < 2)
    (T X : ℕ) :
    (∑ n ∈ Icc 1 X, truncatedOmegaWeight z T n / n) ≤
      truncatedEulerProduct z T X := by
  have hprime {p : ℕ} (hp : p.Prime) : ‖truncatedReciprocalHom z T p‖ < 1 := by
    rw [truncatedReciprocalHom_prime z T hp, Real.norm_eq_abs]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hv : 0 ≤ (if p ≤ T then z else 1 : ℝ) := by split_ifs <;> positivity
    rw [abs_of_nonneg (div_nonneg hv (Nat.cast_nonneg _))]
    apply (div_lt_one (by linarith)).mpr
    split_ifs <;> linarith
  have hgeom := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := truncatedReciprocalHom z T) (fun hp => hprime hp) X.primesLE
  have hf : {p ∈ X.primesLE | p.Prime} = X.primesLE :=
    filter_true_of_mem fun p hp => Nat.prime_of_mem_primesLE hp
  have hprod : (∏ p ∈ X.primesLE with p.Prime,
      (1 - truncatedReciprocalHom z T p)⁻¹) = truncatedEulerProduct z T X := by
    rw [hf, truncatedEulerProduct]
    exact prod_congr rfl fun p hp => congrArg (fun x : ℝ => (1 - x)⁻¹)
      (truncatedReciprocalHom_prime z T (Nat.prime_of_mem_primesLE hp))
  have hhas : HasSum
      (fun n : Nat.factoredNumbers X.primesLE => truncatedOmegaWeight z T n / (n : ℝ))
      (truncatedEulerProduct z T X) := by
    change HasSum (fun n : Nat.factoredNumbers X.primesLE => truncatedReciprocalHom z T n) _
    rw [← hprod]
    exact hgeom.2
  let P : ℕ → Prop := fun n => n ∈ Nat.factoredNumbers X.primesLE
  let t := (Icc 1 X).subtype P
  have hbound : (∑ n ∈ t, truncatedOmegaWeight z T n / (n : ℝ)) ≤
      truncatedEulerProduct z T X :=
    sum_le_hasSum t (fun n _ => div_nonneg (truncatedOmegaWeight_nonneg hz0 _ _)
      (Nat.cast_nonneg _)) hhas
  have hmap : t.map (Function.Embedding.subtype P) = Icc 1 X := by
    apply subtype_map_of_mem
    intro n hn
    change n ∈ Nat.factoredNumbers X.primesLE
    rw [Nat.mem_factoredNumbers']
    intro p hp hpn
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Icc.mp hn).1 hpn).trans
      (mem_Icc.mp hn).2, hp⟩
  simpa only [← hmap, sum_map, Function.Embedding.coe_subtype] using hbound

/-- `lem:ew`: splitting the ordinary Mertens product from the truncated mean.
-/
theorem truncatedEulerProduct_eq {z : ℝ} (hz : z < 2) {T X : ℕ} (hTX : T ≤ X) :
    truncatedEulerProduct z T X =
      LambertDigits.Rates.primeEulerProduct X * LambertDigits.Rates.rankinEulerProduct z T := by
  have hfilter : {p ∈ X.primesLE | p ≤ T} = T.primesLE := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hpX, hprime⟩, hpT⟩; exact ⟨hpT, hprime⟩
    · rintro ⟨hpT, hprime⟩; exact ⟨⟨hpT.trans hTX, hprime⟩, hpT⟩
  have hid (p : ℕ) (hp : p ∈ X.primesLE) :
      (1 - (if p ≤ T then z else 1) / (p : ℝ))⁻¹ =
        (1 - 1 / (p : ℝ))⁻¹ * (if p ≤ T then LambertDigits.Rates.rankinLocalFactor z p else 1) := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hden : 1 - 1 / (p : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_one (by linarith)).mpr hp1))
    split_ifs
    · change (1 - z / (p : ℝ))⁻¹ =
        (1 - 1 / (p : ℝ))⁻¹ * ((1 - 1 / (p : ℝ)) * (1 - z / (p : ℝ))⁻¹)
      rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
    · simp
  rw [truncatedEulerProduct, prod_congr rfl hid, prod_mul_distrib]
  simp only [prod_ite, prod_const_one, mul_one, hfilter,
    LambertDigits.Rates.primeEulerProduct, LambertDigits.Rates.rankinEulerProduct]

/-- `lem:ew`: the lower truncated moment before Mertens simplification.
-/
theorem truncatedOmegaWeight_lower_mean {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {T X : ℕ} (hTX : T ≤ X) (hX : 2 ≤ X) :
    (∑ n ∈ Icc 1 X, truncatedOmegaWeight z T n) ≤
      (Real.log 4 + (Real.exp 1)⁻¹) * X / Real.log X *
        (LambertDigits.Rates.primeEulerProduct X * LambertDigits.Rates.rankinEulerProduct z T) := by
  have hmean := divisor_monotone_sum_le (truncatedOmegaWeight z T)
    (truncatedOmegaWeight_nonneg hz0 T)
    (fun d n hn hdn => truncatedOmegaWeight_le_of_dvd hz0 hz1 T hn hdn) hX
  have hrecip := sum_truncatedOmegaWeight_div_le hz0 (by linarith : z < 2) T X
  rw [truncatedEulerProduct_eq (by linarith) hTX] at hrecip
  exact hmean.trans (mul_le_mul_of_nonneg_left hrecip (by positivity))

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.sum_truncatedOmegaWeight_div_le
#print axioms LambertDigits.Primes.Shifted.truncatedEulerProduct_eq
#print axioms LambertDigits.Primes.Shifted.truncatedOmegaWeight_lower_mean
