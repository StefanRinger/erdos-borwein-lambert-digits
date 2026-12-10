import LambertDigits.Binary.TypeDensityMoment
import LambertDigits.Binary.ProxyIdentity

/-!
# Denominator and size control for the actual rational type weight

Both controls use one fixed natural constant times the arithmetic type height.
They include exceptional valuation-zero factors and arbitrary allowed signs.
-/

noncomputable section

open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary

private theorem finsupp_sum_split (f : ℕ →₀ ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, f p) + (∑ p ∈ f.support \ S, f p) = f.sum (fun _ v => v) := by
  have hs : (∑ p ∈ S ∩ f.support, f p) = ∑ p ∈ S, f p := by
    apply sum_subset inter_subset_left
    intro p hp hnot
    exact Finsupp.notMem_support_iff.mp (fun hpf => hnot (mem_inter.mpr ⟨hp, hpf⟩))
  rw [← hs, inter_comm]
  exact sum_inter_add_sum_sdiff _ _ _

def typeDenominatorExponent {a : ℕ} (d : GeneralLocalData a) (T : LocalType) : ℕ :=
  (∑ p ∈ d.S₀, if T.1 p = 0 then 0 else 1) +
    ∑ p ∈ T.1.support \ d.S₀, if 2 ≤ T.1 p then 1 else 0

def typeNumerator {a : ℕ} (d : GeneralLocalData a) (T : LocalType) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (T.1 p)) *
    ∏ p ∈ T.1.support \ d.S₀, if 2 ≤ T.1 p then d.G p (T.1 p) else 1

theorem typeDenominatorExponent_le_height {a : ℕ} (d : GeneralLocalData a) (T : LocalType) :
    typeDenominatorExponent d T ≤ typeHeight T := by
  have hS : (∑ p ∈ d.S₀, if T.1 p = 0 then 0 else 1) ≤ ∑ p ∈ d.S₀, T.1 p := by
    apply sum_le_sum
    intro p hp
    split_ifs <;> omega
  have hO : (∑ p ∈ T.1.support \ d.S₀, if 2 ≤ T.1 p then 1 else 0) ≤
      ∑ p ∈ T.1.support \ d.S₀, T.1 p := by
    apply sum_le_sum
    intro p hp
    split_ifs <;> omega
  have hh := add_le_add hS hO
  rw [finsupp_sum_split] at hh
  exact hh.trans (Nat.le_add_left _ 1)

theorem typeWeight_eq_numerator_div {a : ℕ} (d : GeneralLocalData a) (T : LocalType) :
    typeWeight d T = (typeNumerator d T : ℚ) / (a : ℚ) ^ typeDenominatorExponent d T := by
  have hg : (∏ p ∈ T.1.support \ d.S₀,
        if 2 ≤ T.1 p then (d.G p (T.1 p) : ℚ) / a else 1) =
      ((∏ p ∈ T.1.support \ d.S₀,
        if 2 ≤ T.1 p then d.G p (T.1 p) else 1 : ℤ) : ℚ) /
          (a : ℚ) ^ (∑ p ∈ T.1.support \ d.S₀, if 2 ≤ T.1 p then 1 else 0) := by
    rw [← prod_pow_eq_pow_sum, Int.cast_prod, ← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    split_ifs <;> simp
  rw [typeWeight, hg, prod_div_distrib, prod_pow_eq_pow_sum,
    div_mul_div_comm, ← pow_add]
  congr 1
  simp only [typeNumerator, Int.cast_mul, Int.cast_prod]

theorem typeWeight_mul_pow_int {a : ℕ} (d : GeneralLocalData a) (T : LocalType)
    {L : ℕ} (hL : typeDenominatorExponent d T ≤ L) :
    ∃ z : ℤ, typeWeight d T * (a : ℚ) ^ L = z := by
  have ha : (a : ℚ) ≠ 0 := by
    exact_mod_cast (by have := d.two_le_a; omega : a ≠ 0)
  refine ⟨typeNumerator d T * (a : ℤ) ^ (L - typeDenominatorExponent d T), ?_⟩
  rw [typeWeight_eq_numerator_div,
    show L = typeDenominatorExponent d T + (L - typeDenominatorExponent d T) from
      (Nat.add_sub_of_le hL).symm, pow_add, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ ha)]
  push_cast
  simp only [Nat.add_sub_cancel_left]

def exceptionalGrowthConstant {a : ℕ} (d : GeneralLocalData a) : ℝ := ∏ p ∈ d.S₀, d.C p

theorem one_le_exceptionalGrowthConstant {a : ℕ} (d : GeneralLocalData a) :
    1 ≤ exceptionalGrowthConstant d := by
  apply one_le_prod₀
  intro p hp
  exact d.one_le_C p hp

theorem typeNumerator_abs_le {a : ℕ} (d : GeneralLocalData a) (T : LocalType)
    (hprime : ∀ p ∈ T.1.support, Nat.Prime p) :
    |(typeNumerator d T : ℝ)| ≤
      exceptionalGrowthConstant d * d.K ^ T.1.sum (fun _ v => v) := by
  have hK : 0 ≤ d.K := by have := d.two_le_K; linarith
  have hK1 : 1 ≤ d.K := by have := d.two_le_K; linarith
  have hH : (∏ p ∈ d.S₀, |(d.H p (T.1 p) : ℝ)|) ≤
      exceptionalGrowthConstant d * d.K ^ (∑ p ∈ d.S₀, T.1 p) := by
    calc
      _ ≤ ∏ p ∈ d.S₀, d.C p * d.K ^ T.1 p := by
        exact prod_le_prod₀ (fun p hp => abs_nonneg _) (fun p hp => d.H_growth p hp _)
      _ = _ := by rw [prod_mul_distrib, prod_pow_eq_pow_sum]; rfl
  have hG : (∏ p ∈ T.1.support \ d.S₀,
      |((if 2 ≤ T.1 p then d.G p (T.1 p) else 1 : ℤ) : ℝ)|) ≤
        d.K ^ (∑ p ∈ T.1.support \ d.S₀, T.1 p) := by
    rw [← prod_pow_eq_pow_sum]
    apply prod_le_prod₀ (fun p hp => abs_nonneg _)
    intro p hp
    split_ifs
    · exact d.G_growth p (hprime p (mem_sdiff.mp hp).1) (mem_sdiff.mp hp).2 _
    · simpa using (one_le_pow₀ hK1 : (1 : ℝ) ≤ d.K ^ T.1 p)
  calc
    _ = (∏ p ∈ d.S₀, |(d.H p (T.1 p) : ℝ)|) *
        ∏ p ∈ T.1.support \ d.S₀,
          |((if 2 ≤ T.1 p then d.G p (T.1 p) else 1 : ℤ) : ℝ)| := by
      simp only [typeNumerator, Int.cast_mul, Int.cast_prod, abs_mul, abs_prod]
    _ ≤ (exceptionalGrowthConstant d * d.K ^ (∑ p ∈ d.S₀, T.1 p)) *
        d.K ^ (∑ p ∈ T.1.support \ d.S₀, T.1 p) :=
      mul_le_mul hH hG (prod_nonneg (fun p hp => abs_nonneg _))
        (mul_nonneg (le_trans (by norm_num) (one_le_exceptionalGrowthConstant d))
          (pow_nonneg hK _))
    _ = _ := by rw [mul_assoc, ← pow_add, finsupp_sum_split]

theorem typeWeight_abs_le {a : ℕ} (d : GeneralLocalData a) (T : LocalType)
    (hprime : ∀ p ∈ T.1.support, Nat.Prime p) :
    |(typeWeight d T : ℝ)| ≤
      exceptionalGrowthConstant d * d.K ^ T.1.sum (fun _ v => v) := by
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast (by have := d.two_le_a; omega : 1 ≤ a)
  apply le_trans _ (typeNumerator_abs_le d T hprime)
  rw [typeWeight_eq_numerator_div]
  push_cast
  have haa : |(a : ℝ)| = (a : ℝ) := abs_of_nonneg (Nat.cast_nonneg a)
  rw [abs_div, abs_pow, haa]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ ha)

/-- Uniform integer-power growth, with a constant independent of the type. -/
theorem exists_typeWeight_power_bound {a B : ℕ} (d : GeneralLocalData a) (hB : 2 ≤ B) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ T : LocalType, (∀ p ∈ T.1.support, Nat.Prime p) →
      |(typeWeight d T : ℝ)| ≤ (B : ℝ) ^ (C * typeHeight T) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hmax : 1 ≤ max (exceptionalGrowthConstant d) d.K :=
    (one_le_exceptionalGrowthConstant d).trans (le_max_left _ _)
  obtain ⟨L, hlow, hhigh⟩ := exists_nat_pow_near hmax hB1
  refine ⟨L + 1, by omega, ?_⟩
  intro T hprime
  have hC : exceptionalGrowthConstant d ≤ (B : ℝ) ^ (L + 1) :=
    (le_max_left _ _).trans hhigh.le
  have hK : d.K ≤ (B : ℝ) ^ (L + 1) := (le_max_right _ _).trans hhigh.le
  calc
    _ ≤ exceptionalGrowthConstant d * d.K ^ T.1.sum (fun _ v => v) :=
      typeWeight_abs_le d T hprime
    _ ≤ (B : ℝ) ^ (L + 1) * ((B : ℝ) ^ (L + 1)) ^ T.1.sum (fun _ v => v) :=
      mul_le_mul hC (pow_le_pow_left₀ (by have := d.two_le_K; linarith) hK _)
        (pow_nonneg (by have := d.two_le_K; linarith) _) (pow_nonneg (Nat.cast_nonneg B) _)
    _ = _ := by
      rw [← pow_mul, ← pow_add]
      congr 1
      unfold typeHeight
      ring

/-- A base-`B` denominator exponent bounded linearly by the type height. -/
theorem typeWeight_base_denominator {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hr : 1 ≤ r) (T : LocalType) :
    ∃ z : ℤ, ((c ^ r : ℕ) : ℝ) ^ (t * typeHeight T) * (typeWeight d T : ℝ) = z := by
  have hL : typeDenominatorExponent d T ≤ r * typeHeight T := by
    calc
      _ ≤ typeHeight T := typeDenominatorExponent_le_height d T
      _ = 1 * typeHeight T := (one_mul _).symm
      _ ≤ r * typeHeight T := Nat.mul_le_mul_right _ hr
  obtain ⟨z, hz⟩ := typeWeight_mul_pow_int d T hL
  refine ⟨z, ?_⟩
  have hpow : ((c ^ r : ℕ) : ℚ) ^ (t * typeHeight T) =
      ((c ^ t : ℕ) : ℚ) ^ (r * typeHeight T) := by
    simp only [Nat.cast_pow]
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have hz' : ((c ^ r : ℕ) : ℚ) ^ (t * typeHeight T) * typeWeight d T = z := by
    rw [hpow, mul_comm]
    exact hz
  exact_mod_cast hz'

/-- Simultaneous denominator and size control in the form used by the
elementary circle-orbit estimate. The same constant works for every type. -/
theorem exists_typeWeight_power_control {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ T : LocalType, (∀ p ∈ T.1.support, Nat.Prime p) →
      ∃ b : ℕ, ∃ z : ℤ, b ≤ C * typeHeight T ∧
        ((c ^ r : ℕ) : ℝ) ^ b * (typeWeight d T : ℝ) = z ∧
        |(typeWeight d T : ℝ)| ≤ ((c ^ r : ℕ) : ℝ) ^ (C * typeHeight T) := by
  have hB : 2 ≤ c ^ r := by
    calc
      _ ≤ c := hc
      _ = c ^ 1 := (pow_one _).symm
      _ ≤ c ^ r := Nat.pow_le_pow_right (by omega) hr
  obtain ⟨C₀, hC₀, hbound⟩ := exists_typeWeight_power_bound d hB
  refine ⟨max C₀ t, hC₀.trans (le_max_left _ _), ?_⟩
  intro T hprime
  obtain ⟨z, hz⟩ := typeWeight_base_denominator d hr T
  refine ⟨t * typeHeight T, z, Nat.mul_le_mul_right _ (le_max_right _ _), hz, ?_⟩
  exact (hbound T hprime).trans (pow_le_pow_right₀
    (by exact_mod_cast (by omega : 1 ≤ c ^ r))
    (Nat.mul_le_mul_right _ (le_max_left _ _)))

#print axioms typeWeight_mul_pow_int
#print axioms exists_typeWeight_power_bound
#print axioms exists_typeWeight_power_control

end LambertDigits.Binary
