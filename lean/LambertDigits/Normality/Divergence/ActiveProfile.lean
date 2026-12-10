import LambertDigits.Normality.Divergence.PrimeProfile
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Auxiliary construction for Paper: lem:active-mean (Lemma F.4). -/
def activeWeight (S : Set ℕ) (p v : ℕ) : ℝ :=
  if v = 0 then 1 else
    if v = 1 then (if p ∈ S then 3 / 2 else 1) else (3 / 2) ^ v

/-- Auxiliary construction for Paper: lem:active-mean (Lemma F.4). -/
def activeCorrectionWeight (S : Set ℕ) (p v : ℕ) : ℝ :=
  if v = 0 then 1 else
    if v = 1 then (if p ∈ S then 1 / 2 else 0) else (3 / 2) ^ v

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem activeWeight_nonneg (S : Set ℕ) (p v : ℕ) :
    0 ≤ activeWeight S p v := by
  unfold activeWeight
  split_ifs <;> positivity

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem activeCorrectionWeight_nonneg (S : Set ℕ) (p v : ℕ) :
    0 ≤ activeCorrectionWeight S p v := by
  unfold activeCorrectionWeight
  split_ifs <;> positivity

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
@[simp] theorem activeWeight_zero (S : Set ℕ) (p : ℕ) :
    activeWeight S p 0 = 1 := by simp [activeWeight]

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
@[simp] theorem activeCorrectionWeight_zero (S : Set ℕ) (p : ℕ) :
    activeCorrectionWeight S p 0 = 1 := by simp [activeCorrectionWeight]

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem activeWeight_le_localCorrection (S : Set ℕ) (p v : ℕ) :
    activeWeight S p v ≤
      ∑ i ∈ range (v + 1), activeCorrectionWeight S p i := by
  by_cases hv0 : v = 0
  · simp [hv0]
  by_cases hv1 : v = 1
  · subst v
    by_cases hp : p ∈ S <;>
      norm_num [activeWeight, activeCorrectionWeight, hp,
        Finset.sum_range_succ]
  have hs := single_le_sum
    (fun i (_ : i ∈ range (v + 1)) => activeCorrectionWeight_nonneg S p i)
    (mem_range.mpr (Nat.lt_succ_self v))
  simpa only [activeWeight, activeCorrectionWeight, if_neg hv0,
    if_neg hv1] using hs

/-- Paper: lem:active-mean (Lemma F.4), local convolution majorant. -/
theorem activeProfile_le_convolution (S : Set ℕ) (n : ℕ) :
    primeProfile (activeWeight S) n ≤
      (primeProfile (activeCorrectionWeight S) * ArithmeticFunction.zeta) n := by
  by_cases hn : n = 0
  · simp [hn]
  have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  have hm := (primeProfile_isMultiplicative (activeCorrectionWeight S)).mul hz
  rw [(primeProfile_isMultiplicative (activeWeight S)).multiplicative_factorization _ hn,
    hm.multiplicative_factorization _ hn]
  apply prod_le_prod₀
  · intro p _
    exact primeProfile_nonneg _ (activeWeight_nonneg S) _
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors
      (by simpa only [Nat.support_factorization] using hp)
    change primeProfile (activeWeight S) (p ^ n.factorization p) ≤
      (primeProfile (activeCorrectionWeight S) * ArithmeticFunction.zeta)
        (p ^ n.factorization p)
    rw [primeProfile_prime_pow _ (activeWeight_zero S) hpp,
      ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
    simp_rw [primeProfile_prime_pow _ (activeCorrectionWeight_zero S) hpp]
    exact activeWeight_le_localCorrection S p _

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem activeCorrection_tail_le (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    (∑ v ∈ range k, ((3 / 2 : ℝ) / p) ^ (v + 2)) ≤
      9 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  let r : ℝ := (3 / 2) / p
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr34 : r ≤ 3 / 4 := by
    dsimp [r]
    apply (div_le_iff₀ hp0).mpr
    nlinarith
  have hr1 : r < 1 := by linarith
  have hden : (1 / 4 : ℝ) ≤ 1 - r := by linarith
  have ht : (∑ v ∈ range k, r ^ (v + 2)) =
      r ^ 2 * ∑ v ∈ range k, r ^ v := by
    simp_rw [pow_add]
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  change (∑ v ∈ range k, r ^ (v + 2)) ≤ _
  rw [ht]
  calc
    _ ≤ r ^ 2 * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left (finiteGeometric_le hr0 hr1 k) (sq_nonneg r)
    _ = r ^ 2 / (1 - r) := by ring
    _ ≤ r ^ 2 / (1 / 4) :=
      div_le_div_of_nonneg_left (sq_nonneg r) (by norm_num) hden
    _ = 9 / (p : ℝ) ^ 2 := by
      dsimp [r]
      field_simp [ne_of_gt hp0]
      <;> ring

/-- Paper: lem:active-mean (Lemma F.4), exact linear active term and
    an absolute square-summable local error. -/
theorem activeCorrection_localFactor_le (S : Set ℕ)
    (p : ℕ) (hp : 2 ≤ p) (E : ℕ) :
    (∑ v ∈ range (E + 1),
      activeCorrectionWeight S p v / (p : ℝ) ^ v) ≤
      1 + (if p ∈ S then 1 / (2 * (p : ℝ)) else 0) +
        9 / (p : ℝ) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  cases E with
  | zero =>
      simp only [zero_add, sum_range_one, activeCorrectionWeight_zero,
        pow_zero, div_one]
      have hlinear :
          0 ≤ (if p ∈ S then 1 / (2 * (p : ℝ)) else 0) := by
        split_ifs <;> positivity
      have hquadratic : 0 ≤ 9 / (p : ℝ) ^ 2 := by positivity
      linarith
  | succ k =>
      have hindex : k + 1 + 1 = 2 + k := by omega
      rw [hindex, sum_range_add]
      have hhead : (∑ v ∈ range 2,
          activeCorrectionWeight S p v / (p : ℝ) ^ v) =
          1 + (if p ∈ S then 1 / (2 * (p : ℝ)) else 0) := by
        by_cases hpS : p ∈ S <;>
          simp [Finset.sum_range_succ, activeCorrectionWeight, hpS]
        <;> ring
      have htail : (∑ v ∈ range k,
          activeCorrectionWeight S p (2 + v) / (p : ℝ) ^ (2 + v)) =
          ∑ v ∈ range k, ((3 / 2 : ℝ) / p) ^ (v + 2) := by
        apply sum_congr rfl
        intro v _
        have hv0 : 2 + v ≠ 0 := by omega
        have hv1 : 2 + v ≠ 1 := by omega
        rw [activeCorrectionWeight, if_neg hv0, if_neg hv1,
          ← div_pow, Nat.add_comm 2 v]
      rw [hhead, htail]
      exact add_le_add le_rfl (activeCorrection_tail_le p hp k)

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.activeWeight_nonneg
#print axioms LambertDigits.Normality.Divergence.activeWeight_nonneg
#check LambertDigits.Normality.Divergence.activeCorrectionWeight_nonneg
#print axioms LambertDigits.Normality.Divergence.activeCorrectionWeight_nonneg
#check LambertDigits.Normality.Divergence.activeWeight_zero
#print axioms LambertDigits.Normality.Divergence.activeWeight_zero
#check LambertDigits.Normality.Divergence.activeCorrectionWeight_zero
#print axioms LambertDigits.Normality.Divergence.activeCorrectionWeight_zero
#check LambertDigits.Normality.Divergence.activeWeight_le_localCorrection
#print axioms LambertDigits.Normality.Divergence.activeWeight_le_localCorrection
#check LambertDigits.Normality.Divergence.activeProfile_le_convolution
#print axioms LambertDigits.Normality.Divergence.activeProfile_le_convolution
#check LambertDigits.Normality.Divergence.activeCorrection_tail_le
#print axioms LambertDigits.Normality.Divergence.activeCorrection_tail_le
#check LambertDigits.Normality.Divergence.activeCorrection_localFactor_le
#print axioms LambertDigits.Normality.Divergence.activeCorrection_localFactor_le
