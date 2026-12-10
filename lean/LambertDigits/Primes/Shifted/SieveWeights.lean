import LambertDigits.Primes.Shifted.MertensBounds
import LambertDigits.Rates.RankinProducts
import Mathlib.Data.Nat.PrimeFin

/-! # The uniform Euler factor for the shifted-prime sieve

The factors omitted from the two-dimensional sieve are retained in a
multiplicative weight. Its square-reciprocal correction is uniformly bounded.
-/

noncomputable section
open Finset Real ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:shifted-omega`: the correction for primes dividing a modulus.
-/
def sieveWeight (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 + 4 / (p : ℝ))

theorem sieveWeight_nonneg (n : ℕ) : 0 ≤ sieveWeight n :=
  prod_nonneg fun p hp => by positivity

theorem sieveWeight_mul {m n : ℕ} (hmn : m.Coprime n) :
    sieveWeight (m * n) = sieveWeight m * sieveWeight n := by
  rw [sieveWeight, hmn.primeFactors_mul, prod_union hmn.disjoint_primeFactors]
  rfl

theorem sieveWeight_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sieveWeight (p ^ (k + 1)) = 1 + 4 / (p : ℝ) := by
  simp [sieveWeight, Nat.primeFactors_pow_succ, hp.primeFactors]

/-- The reciprocal sieve weight, with the prime-factor generating parameter. -/
def sieveReciprocal (w : ℝ) (n : ℕ) : ℝ :=
  w ^ cardFactors n * sieveWeight n / (n : ℝ)

theorem sieveReciprocal_nonneg {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    0 ≤ sieveReciprocal w n :=
  div_nonneg (mul_nonneg (pow_nonneg hw _) (sieveWeight_nonneg n)) (Nat.cast_nonneg n)

theorem sieveReciprocal_one (w : ℝ) : sieveReciprocal w 1 = 1 := by
  simp [sieveReciprocal, sieveWeight]

theorem sieveReciprocal_mul (w : ℝ) {m n : ℕ} (hmn : m.Coprime n) :
    sieveReciprocal w (m * n) = sieveReciprocal w m * sieveReciprocal w n := by
  by_cases hm : m = 0
  · simp [hm, sieveReciprocal]
  by_cases hn : n = 0
  · simp [hn, sieveReciprocal]
  rw [sieveReciprocal, cardFactors_mul hm hn, sieveWeight_mul hmn,
    Nat.cast_mul, pow_add]
  unfold sieveReciprocal
  ring

theorem sieveReciprocal_prime_pow {w : ℝ} {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sieveReciprocal w (p ^ (k + 1)) =
      (1 + 4 / (p : ℝ)) * (w / (p : ℝ)) ^ (k + 1) := by
  rw [sieveReciprocal, cardFactors_apply_prime_pow hp,
    sieveWeight_prime_pow hp, Nat.cast_pow, div_pow]
  ring

theorem sieveReciprocal_prime_summable {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖sieveReciprocal w (p ^ k)‖) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hratio : ‖w / (p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hw0 (by positivity))]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hs := (summable_geometric_of_norm_lt_one hratio).mul_left (1 + 4 / (p : ℝ))
  have hshift : Summable (fun k : ℕ => sieveReciprocal w (p ^ (k + 1))) := by
    simpa only [sieveReciprocal_prime_pow hp] using
      ((summable_nat_add_iff 1).2 hs)
  have hall : Summable (fun k : ℕ => sieveReciprocal w (p ^ k)) :=
    (summable_nat_add_iff 1).1 hshift
  exact hall.norm

/-- The exact local factor, including the square-reciprocal correction. -/
theorem sieveReciprocal_prime_tsum {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, sieveReciprocal w (p ^ k)) =
      (1 + 4 * w / (p : ℝ) ^ 2) * (1 - w / (p : ℝ))⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hratio : ‖w / (p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hw0 (by positivity))]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hg := hasSum_geometric_of_norm_lt_one hratio
  have hs := (sieveReciprocal_prime_summable hw0 hw1 hp).of_norm
  have hsplit := hs.sum_add_tsum_nat_add 1
  have ht : (∑' k : ℕ, sieveReciprocal w (p ^ (k + 1))) =
      (1 + 4 / (p : ℝ)) * (w / (p : ℝ)) * (1 - w / (p : ℝ))⁻¹ := by
    simp_rw [sieveReciprocal_prime_pow hp]
    simp only [pow_succ]
    rw [show (fun k : ℕ => (1 + 4 / (p : ℝ)) * ((w / (p : ℝ)) ^ k * (w / (p : ℝ)))) =
      (fun k : ℕ => ((1 + 4 / (p : ℝ)) * (w / (p : ℝ))) * (w / (p : ℝ)) ^ k) by
        funext k; ring]
    rw [tsum_mul_left, hg.tsum_eq]
  simp only [sum_range_one, pow_zero, sieveReciprocal_one] at hsplit
  rw [← hsplit, ht]
  have hd : 1 - w / (p : ℝ) ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  field_simp [hp0, show (p : ℝ) - w ≠ 0 by linarith]
  ring

/-- The square-reciprocal correction is bounded independently of the cutoff. -/
theorem sieveCorrectionProduct_le (T : ℕ) :
    (∏ p ∈ T.primesLE, (1 + 4 / (p : ℝ) ^ 2)) ≤ Real.exp 8 := by
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsum : (∑ p ∈ T.primesLE, (1 / (p : ℝ) ^ 2)) ≤ 2 := by
    have h := hsumm.sum_le_tsum T.primesLE
      (fun n hn => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have ht := LambertDigits.Rates.nat_rpow_sum_le (s := 2) (by norm_num)
    have h' : (∑ p ∈ T.primesLE, (1 / (p : ℝ) ^ 2)) ≤
        ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) := by
      simpa only [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, one_div] using h
    norm_num only [show (1 : ℝ) + 1 / (2 - 1) = 2 by norm_num] at ht
    exact h'.trans ht
  calc
    (∏ p ∈ T.primesLE, (1 + 4 / (p : ℝ) ^ 2)) ≤
        ∏ p ∈ T.primesLE, Real.exp (4 / (p : ℝ) ^ 2) := by
      apply prod_le_prod₀
      · intro p hp; positivity
      · intro p hp
        simpa only [add_comm] using Real.add_one_le_exp (4 / (p : ℝ) ^ 2)
    _ = Real.exp (∑ p ∈ T.primesLE, 4 / (p : ℝ) ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 8 := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 4)
      simpa only [mul_sum, mul_one_div, show (4 : ℝ) * 2 = 8 by norm_num] using h

/-- `lem:shifted-omega`: the full smooth reciprocal generating sum.
-/
theorem smooth_sieveReciprocal_sum_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (T : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ Nat.factoredNumbers T.primesLE) :
    (∑ a ∈ A, sieveReciprocal w a) ≤
      Real.exp 8 * LambertDigits.Rates.factorEulerProduct w T := by
  have hh := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := sieveReciprocal w) (sieveReciprocal_one w) (fun h => sieveReciprocal_mul w h)
    (fun hp => sieveReciprocal_prime_summable hw0 hw1 hp) T.primesLE
  have hf : {p ∈ T.primesLE | p.Prime} = T.primesLE :=
    filter_true_of_mem fun p hp => Nat.prime_of_mem_primesLE hp
  have hprod : (∏ p ∈ T.primesLE with p.Prime, ∑' k : ℕ, sieveReciprocal w (p ^ k)) =
      ∏ p ∈ T.primesLE, ((1 + 4 * w / (p : ℝ) ^ 2) * (1 - w / (p : ℝ))⁻¹) := by
    rw [hf]
    exact prod_congr rfl fun p hp => sieveReciprocal_prime_tsum hw0 hw1 (Nat.prime_of_mem_primesLE hp)
  rw [hprod] at hh
  let t := A.subtype (fun a => a ∈ Nat.factoredNumbers T.primesLE)
  have hmap : t.map (Function.Embedding.subtype _) = A := subtype_map_of_mem hA
  have hbound := sum_le_hasSum t (fun a _ => sieveReciprocal_nonneg hw0 a) hh.2
  have hbound' : (∑ a ∈ A, sieveReciprocal w a) ≤
      ∏ p ∈ T.primesLE, ((1 + 4 * w / (p : ℝ) ^ 2) * (1 - w / (p : ℝ))⁻¹) := by
    simpa only [← hmap, sum_map, Function.Embedding.coe_subtype] using hbound
  refine hbound'.trans ?_
  rw [prod_mul_distrib]
  change (∏ p ∈ T.primesLE, (1 + 4 * w / (p : ℝ) ^ 2)) *
    LambertDigits.Rates.factorEulerProduct w T ≤ _
  apply mul_le_mul_of_nonneg_right _ (le_of_lt (by
    unfold LambertDigits.Rates.factorEulerProduct
    apply prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))))
  apply le_trans _ (sieveCorrectionProduct_le T)
  apply prod_le_prod₀
  · intro p hp; positivity
  · intro p hp
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith

/-- The generating sum has the uniform logarithmic exponent for every parameter
between zero and one; its constant does not depend on that parameter. -/
theorem exists_smooth_sieveReciprocal_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 2 ≤ T → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      ∀ A : Finset ℕ, (∀ a ∈ A, a ∈ Nat.factoredNumbers T.primesLE) →
        (∑ a ∈ A, sieveReciprocal w a) ≤ C * (Real.log (T : ℝ)) ^ w := by
  obtain ⟨M, hM, hbound⟩ := exists_primeEulerProduct_log_bound
  let D : ℝ := max M 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  refine ⟨Real.exp 8 * D, mul_pos (Real.exp_pos _) hD0, ?_⟩
  intro T hT w hw0 hw1 A hA
  have hl : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hp := LambertDigits.Rates.factorEulerProduct_le_mertens_rpow hw0 hw1 T
  have hMD : LambertDigits.Rates.primeEulerProduct T ≤ D * Real.log (T : ℝ) :=
    (hbound T hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl.le)
  have hdw : D ^ w ≤ D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD1 hw1
  calc
    (∑ a ∈ A, sieveReciprocal w a) ≤ Real.exp 8 * LambertDigits.Rates.factorEulerProduct w T :=
      smooth_sieveReciprocal_sum_le hw0 hw1 T A hA
    _ ≤ Real.exp 8 * (LambertDigits.Rates.primeEulerProduct T) ^ w :=
      mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
    _ ≤ Real.exp 8 * (D * Real.log (T : ℝ)) ^ w :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (LambertDigits.Rates.primeEulerProduct_pos T).le hMD hw0)
        (Real.exp_pos _).le
    _ = Real.exp 8 * (D ^ w * (Real.log (T : ℝ)) ^ w) := by
      rw [Real.mul_rpow hD0.le hl.le]
    _ ≤ Real.exp 8 * (D * (Real.log (T : ℝ)) ^ w) := by
      gcongr
    _ = (Real.exp 8 * D) * (Real.log (T : ℝ)) ^ w := by ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.sieveWeight_nonneg
#print axioms LambertDigits.Primes.Shifted.sieveWeight_mul
#print axioms LambertDigits.Primes.Shifted.sieveWeight_prime_pow
#print axioms LambertDigits.Primes.Shifted.sieveReciprocal_nonneg
#print axioms LambertDigits.Primes.Shifted.sieveReciprocal_one
#print axioms LambertDigits.Primes.Shifted.sieveReciprocal_mul
#print axioms LambertDigits.Primes.Shifted.sieveReciprocal_prime_pow
#print axioms LambertDigits.Primes.Shifted.sieveReciprocal_prime_summable
#print axioms LambertDigits.Primes.Shifted.sieveReciprocal_prime_tsum
#print axioms LambertDigits.Primes.Shifted.sieveCorrectionProduct_le
#print axioms LambertDigits.Primes.Shifted.smooth_sieveReciprocal_sum_le

#print axioms LambertDigits.Primes.Shifted.exists_smooth_sieveReciprocal_log_bound
