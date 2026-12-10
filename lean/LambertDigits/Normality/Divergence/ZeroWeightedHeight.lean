import LambertDigits.Normality.Divergence.ZeroHeightMean
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightWeights

/-! # Weighted actual heights for the divergence class -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace LambertDigits.Normality.Divergence
namespace WeightedHeight

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
abbrev Index := Unit ⊕ ((ℕ × ℕ) ⊕ (ℕ ⊕ (ℕ × ℕ)))

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
def indices {a : ℕ} (d : MStarDataDiv a) (w E : ℕ) : Finset Index :=
  (univ : Finset Unit).disjSum
    ((d.S₀ ×ˢ Icc 1 (E - 1)).disjSum
      (LambertDigits.Digits.Foundation.Resonant.smallHeightWeightIndex w E))

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
def divisor : Index → ℕ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl pv) => pv.1 ^ pv.2
  | Sum.inr (Sum.inr i) => LambertDigits.Digits.Foundation.Resonant.smallHeightWeightDivisor i

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
def coefficient {a : ℕ} (d : MStarDataDiv a) (c : ℕ) : Index → ℝ
  | Sum.inl _ => Real.log d.growthConstant / Real.log (c : ℝ)
  | Sum.inr (Sum.inl _) => Real.log d.K / Real.log (c : ℝ)
  | Sum.inr (Sum.inr i) => (Real.log d.K / Real.log (c : ℝ)) *
      LambertDigits.Digits.Foundation.Resonant.smallHeightWeightCoefficient 1 i

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
def weight {a : ℕ} (d : MStarDataDiv a) (c w E m : ℕ) : ℝ :=
  LambertDigits.Digits.Foundation.Resonant.divisorWeight (indices d w E) divisor (coefficient d c) m

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
def mass {a : ℕ} (d : MStarDataDiv a) (c w E : ℕ) : ℝ :=
  LambertDigits.Digits.Foundation.Resonant.divisorWeightMass (indices d w E) divisor (coefficient d c)

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem coefficient_nonneg {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c)
    (i : Index) : 0 ≤ coefficient d c i := by
  have hlogc : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega))
  have hC : 0 ≤ Real.log d.growthConstant := Real.log_nonneg d.one_le_growthConstant
  have hK : 0 ≤ Real.log d.K :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans d.two_le_K)
  cases i with
  | inl _ => exact div_nonneg hC hlogc
  | inr i =>
    cases i with
    | inl _ => exact div_nonneg hK hlogc
    | inr i =>
      exact mul_nonneg (div_nonneg hK hlogc)
        (LambertDigits.Digits.Foundation.Resonant.smallHeightWeightCoefficient_nonneg 1 i)

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem divisor_pos {a : ℕ} (d : MStarDataDiv a) {w E : ℕ} {i : Index}
    (hi : i ∈ indices d w E) : 0 < divisor i := by
  cases i with
  | inl _ => exact Nat.zero_lt_one
  | inr i =>
    cases i with
    | inl pv =>
      have hpv : pv ∈ d.S₀ ×ˢ Icc 1 (E - 1) := by simpa [indices] using hi
      exact pow_pos (d.S₀_prime pv.1 (mem_product.mp hpv).1).pos _
    | inr i =>
      have hi' : i ∈ LambertDigits.Digits.Foundation.Resonant.smallHeightWeightIndex w E := by
        simpa [indices] using hi
      exact LambertDigits.Digits.Foundation.Resonant.smallHeightWeightDivisor_pos hi'

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem divisor_coprime {a : ℕ} (d : MStarDataDiv a) {w E p : ℕ}
    (hS : ∀ q ∈ d.S₀, q ≤ w) (hp : p.Prime) (hpw : w < p)
    {i : Index} (hi : i ∈ indices d w E) : Nat.Coprime p (divisor i) := by
  cases i with
  | inl _ => simp [divisor]
  | inr i =>
    cases i with
    | inl qv =>
      have hqv : qv ∈ d.S₀ ×ˢ Icc 1 (E - 1) := by simpa [indices] using hi
      have hq := (mem_product.mp hqv).1
      have hqw := hS qv.1 hq
      exact ((Nat.coprime_primes hp (d.S₀_prime qv.1 hq)).mpr (by omega)).pow_right _
    | inr i =>
      have hi' : i ∈ LambertDigits.Digits.Foundation.Resonant.smallHeightWeightIndex w E := by
        simpa [indices] using hi
      exact LambertDigits.Digits.Foundation.Resonant.smallHeightWeightDivisor_coprime hp hpw hi'

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem weight_eq {a : ℕ} (d : MStarDataDiv a) (c w E m : ℕ) :
    weight d c w E m = Real.log d.growthConstant / Real.log (c : ℝ) +
      (Real.log d.K / Real.log (c : ℝ)) *
        (∑ p ∈ d.S₀, (cappedValuation p E m : ℝ)) +
      (Real.log d.K / Real.log (c : ℝ)) *
        LambertDigits.Digits.Foundation.Resonant.divisorWeight
          (LambertDigits.Digits.Foundation.Resonant.smallHeightWeightIndex w E)
          LambertDigits.Digits.Foundation.Resonant.smallHeightWeightDivisor
          (LambertDigits.Digits.Foundation.Resonant.smallHeightWeightCoefficient 1) m := by
  let k : ℝ := Real.log d.K / Real.log (c : ℝ)
  have hlocal (p : ℕ) :
      (∑ v ∈ Icc 1 (E - 1), if p ^ v ∣ m then k else 0) =
        k * (cappedValuation p E m : ℝ) := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, cappedValuation]
    ring
  unfold weight LambertDigits.Digits.Foundation.Resonant.divisorWeight indices
  rw [sum_disjSum, sum_disjSum, sum_product]
  simp only [divisor, coefficient, one_dvd, if_true, Fintype.sum_unique]
  change Real.log d.growthConstant / Real.log (c : ℝ) +
    ((∑ p ∈ d.S₀, ∑ v ∈ Icc 1 (E - 1), if p ^ v ∣ m then k else 0) +
      ∑ i ∈ LambertDigits.Digits.Foundation.Resonant.smallHeightWeightIndex w E,
        if LambertDigits.Digits.Foundation.Resonant.smallHeightWeightDivisor i ∣ m then
          k * LambertDigits.Digits.Foundation.Resonant.smallHeightWeightCoefficient 1 i else 0) = _
  simp_rw [hlocal]
  rw [← mul_sum]
  have hold : (∑ i ∈ LambertDigits.Digits.Foundation.Resonant.smallHeightWeightIndex w E,
      if LambertDigits.Digits.Foundation.Resonant.smallHeightWeightDivisor i ∣ m then
        k * LambertDigits.Digits.Foundation.Resonant.smallHeightWeightCoefficient 1 i else 0) =
      k * ∑ i ∈ LambertDigits.Digits.Foundation.Resonant.smallHeightWeightIndex w E,
        if LambertDigits.Digits.Foundation.Resonant.smallHeightWeightDivisor i ∣ m then
          LambertDigits.Digits.Foundation.Resonant.smallHeightWeightCoefficient 1 i else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> ring
  rw [hold]
  dsimp [k]
  ring

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem mass_eq {a : ℕ} (d : MStarDataDiv a) (c w E : ℕ) :
    mass d c w E = Real.log d.growthConstant / Real.log (c : ℝ) +
      (Real.log d.K / Real.log (c : ℝ)) *
        (∑ p ∈ d.S₀, ∑ v ∈ Icc 1 (E - 1), 1 / (p : ℝ) ^ v) +
      (Real.log d.K / Real.log (c : ℝ)) *
        LambertDigits.Digits.Foundation.Resonant.divisorWeightMass
          (LambertDigits.Digits.Foundation.Resonant.smallHeightWeightIndex w E)
          LambertDigits.Digits.Foundation.Resonant.smallHeightWeightDivisor
          (LambertDigits.Digits.Foundation.Resonant.smallHeightWeightCoefficient 1) := by
  let k : ℝ := Real.log d.K / Real.log (c : ℝ)
  have hlocal (p : ℕ) :
      (∑ v ∈ Icc 1 (E - 1), k / (p : ℝ) ^ v) =
        k * ∑ v ∈ Icc 1 (E - 1), 1 / (p : ℝ) ^ v := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    ring
  unfold mass LambertDigits.Digits.Foundation.Resonant.divisorWeightMass indices
  rw [sum_disjSum, sum_disjSum, sum_product]
  simp only [divisor, coefficient, Nat.cast_one, div_one, Fintype.sum_unique, Nat.cast_pow]
  change Real.log d.growthConstant / Real.log (c : ℝ) +
    ((∑ p ∈ d.S₀, ∑ v ∈ Icc 1 (E - 1), k / (p : ℝ) ^ v) +
      ∑ i ∈ LambertDigits.Digits.Foundation.Resonant.smallHeightWeightIndex w E,
        (k * LambertDigits.Digits.Foundation.Resonant.smallHeightWeightCoefficient 1 i) /
          (LambertDigits.Digits.Foundation.Resonant.smallHeightWeightDivisor i : ℝ)) = _
  simp_rw [hlocal]
  rw [← mul_sum]
  have hold : (∑ i ∈ LambertDigits.Digits.Foundation.Resonant.smallHeightWeightIndex w E,
      (k * LambertDigits.Digits.Foundation.Resonant.smallHeightWeightCoefficient 1 i) /
        (LambertDigits.Digits.Foundation.Resonant.smallHeightWeightDivisor i : ℝ)) =
      k * ∑ i ∈ LambertDigits.Digits.Foundation.Resonant.smallHeightWeightIndex w E,
        LambertDigits.Digits.Foundation.Resonant.smallHeightWeightCoefficient 1 i /
          (LambertDigits.Digits.Foundation.Resonant.smallHeightWeightDivisor i : ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hold]
  dsimp [k]
  ring

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem prime_cap_mass_le {p : ℕ} (hp : p.Prime) (E : ℕ) :
    (∑ v ∈ Icc 1 (E - 1), 1 / (p : ℝ) ^ v) ≤ 1 / ((p : ℝ) - 1) := by
  have hset : Icc 1 (E - 1) = Ico 1 E := by
    ext v
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hset]
  simp_rw [one_div, ← inv_pow]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := E)
    (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1)
  apply hg.trans_eq
  have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem mass_le {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c) (w E : ℕ) :
    mass d c w E ≤ d.residueHeightMeanBound c - 1 := by
  have hk : 0 ≤ Real.log d.K / Real.log (c : ℝ) := div_nonneg
    (Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans d.two_le_K))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega)))
  have hsum := sum_le_sum (fun p hp => prime_cap_mass_le (d.S₀_prime p hp) E)
  have hordinary := LambertDigits.Digits.Foundation.Resonant.smallHeightWeightMass_le w E 1
  rw [mass_eq]
  calc
    _ ≤ Real.log d.growthConstant / Real.log (c : ℝ) +
        (Real.log d.K / Real.log (c : ℝ)) *
          (∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1)) +
        (Real.log d.K / Real.log (c : ℝ)) * 3 := by
      exact add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hk))
        (mul_le_mul_of_nonneg_left (by simpa using hordinary) hk)
    _ = _ := by unfold MStarDataDiv.residueHeightMeanBound; ring

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem cap_le_prefix_cap {p m X : ℕ} (hp : p.Prime) (hm : m ∈ Ioc 0 X) (e : ℕ) :
    cappedValuation p e m ≤ cappedValuation p (X + 3) m := by
  have hm0 := Nat.ne_of_gt (mem_Ioc.mp hm).1
  have hno := LambertDigits.Digits.Foundation.Resonant.noSmallOverflow_of_prefix (T := p) hm p
    (LambertDigits.Digits.Foundation.Resonant.mem_smallPrimeWindow.mpr ⟨hp, le_rfl⟩)
  rw [cappedValuation_eq_factorization hp hm0 (by omega : 0 < X + 3) hno,
    cappedValuation_eq_min hp hm0]
  exact min_le_left _ _

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem repeated_le_prefix_cap (w : ℕ) (e : ℕ → ℕ) {m X : ℕ}
    (hm : m ∈ Ioc 0 X) :
    LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w e m ≤
      LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (fun _ => X + 3) m := by
  unfold LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight
  apply sum_le_sum
  intro p hp
  have hprime := (LambertDigits.Digits.Foundation.Resonant.mem_smallPrimeWindow.mp hp).1
  have hv : LambertDigits.Digits.Foundation.Resonant.cappedValuation p (e p) m ≤
      LambertDigits.Digits.Foundation.Resonant.cappedValuation p (X + 3) m := by
    simpa only [← cappedValuation_eq_alt] using cap_le_prefix_cap hprime hm (e p)
  unfold LambertDigits.Digits.Foundation.Resonant.cappedRepeatedWeight
  by_cases hleft : 2 ≤ LambertDigits.Digits.Foundation.Resonant.cappedValuation p (e p) m
  · rw [if_pos hleft, if_pos (hleft.trans hv)]
    exact hv
  · rw [if_neg hleft]
    exact Nat.zero_le _

/-- Paper: zero:onepoint. Literal local weighted-count argument.
-/
theorem residueHeight_le_weight {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c)
    (w : ℕ) {m X : ℕ} (hm : m ∈ Ioc 0 X) :
    (d.residueHeight c w m : ℝ) ≤ 1 + weight d c w (X + 3) m := by
  have hk : 0 ≤ Real.log d.K / Real.log (c : ℝ) := div_nonneg
    (Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans d.two_le_K))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega)))
  have hrest : d.cappedRestExponent w m ≤
      (∑ p ∈ d.S₀, cappedValuation p (X + 3) m) +
        LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (fun _ => X + 3) m := by
    unfold MStarDataDiv.cappedRestExponent
    apply add_le_add
    · exact sum_le_sum (fun p hp => cap_le_prefix_cap (d.S₀_prime p hp) hm _)
    · exact (d.ordinary_cappedRestExponent_le w m).trans
        (repeated_le_prefix_cap w (supportExponent w) hm)
  have hrestR : (d.cappedRestExponent w m : ℝ) ≤
      (∑ p ∈ d.S₀, (cappedValuation p (X + 3) m : ℝ)) +
        (LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (fun _ => X + 3) m : ℝ) := by
    exact_mod_cast hrest
  apply (d.residueHeight_le_log_bound hc w m).trans
  rw [weight_eq, LambertDigits.Digits.Foundation.Resonant.smallHeightWeight_eq w (X + 3) 1 m (by omega)]
  simp only [Nat.cast_one, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hrestR hk]

#print axioms coefficient_nonneg
#print axioms divisor_coprime
#print axioms mass_le
#print axioms residueHeight_le_weight

#check @Index
#print axioms Index
#check @indices
#print axioms indices
#check @divisor
#print axioms divisor
#check @coefficient
#print axioms coefficient
#check @weight
#print axioms weight
#check @mass
#print axioms mass
#check @coefficient_nonneg
#print axioms coefficient_nonneg
#check @divisor_pos
#print axioms divisor_pos
#check @divisor_coprime
#print axioms divisor_coprime
#check @weight_eq
#print axioms weight_eq
#check @mass_eq
#print axioms mass_eq
#check @prime_cap_mass_le
#print axioms prime_cap_mass_le
#check @mass_le
#print axioms mass_le
#check @cap_le_prefix_cap
#print axioms cap_le_prefix_cap
#check @repeated_le_prefix_cap
#print axioms repeated_le_prefix_cap
#check @residueHeight_le_weight
#print axioms residueHeight_le_weight

end WeightedHeight
end LambertDigits.Normality.Divergence
