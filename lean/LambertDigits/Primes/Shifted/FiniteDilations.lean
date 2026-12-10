import LambertDigits.Primes.Shifted.ShiftedMoments
import LambertDigits.Primes.Shifted.DilatedMoments

/-! # Finite unions of dilated shifted prime indices

The indicator of any subset is dominated by the sum of the actual
nonnegative dilated indicators. The fractional power is always taken
after the complete positive divisor tail.
-/

noncomputable section
open Finset Filter LambertDigits.Divisors
open scoped Classical BigOperators Topology
namespace LambertDigits.Primes.Shifted

/-- proof of `cor:pisot-prime-shifts`: the finite union of the
positive integer dilates indexed by K.
-/
def finiteDilatedShiftedPrimes (s : ℤ) (K : Finset ℕ) : Set ℕ :=
  {a : ℕ | ∃ k ∈ K, ∃ b ∈ positiveShiftedPrimes s, a = k*b}

/-- The zero coefficient sequence has every positive fractional
whole-tail moment. -/
theorem zero_hasLargeDivisorMoment {α : ℝ} (hα : 0 < α) :
    HasLargeDivisorMoment (fun _ : ℕ => (0 : ℤ)) α := by
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  intro R N
  simp [positiveDivisorTail, Real.zero_rpow hα.ne']

/-- Finite sums preserve a common positive fractional moment. -/
theorem HasLargeDivisorMoment.finset_sum {ι : Type*} (K : Finset ι)
    (c : ι → ℕ → ℤ) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : ∀ i ∈ K, HasLargeDivisorMoment (c i) α) :
    HasLargeDivisorMoment (fun a => ∑ i ∈ K, c i a) α := by
  induction K using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero_hasLargeDivisorMoment hα
  | @insert i K hi ih =>
    have hci := hc i (mem_insert_self i K)
    have hcK := ih (fun j hj => hc j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using hci.add hcK hα.le hα1

/-- A dilated indicator remains a nonnegative integer coefficient. -/
theorem dilate_indicator_nonneg (k : ℕ) (S : Set ℕ) (a : ℕ) :
    0 ≤ dilateCoefficient k (indicatorCoefficients S) a := by
  dsimp [dilateCoefficient, indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients]
  split_ifs <;> norm_num

/-- An indicator supported on a finite union of dilates is bounded
by the sum of those indicators, with no disjointness assumption. -/
theorem indicator_le_sum_dilates (s : ℤ) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k) (A : Set ℕ)
    (hA : A ⊆ finiteDilatedShiftedPrimes s K) (a : ℕ) :
    indicatorCoefficients A a ≤
      ∑ k ∈ K, dilateCoefficient k (indicatorCoefficients (positiveShiftedPrimes s)) a := by
  by_cases ha : a ∈ A
  · obtain ⟨k, hk, b, hb, hab⟩ := hA ha
    have hk0 := hK k hk
    have he : dilateCoefficient k (indicatorCoefficients (positiveShiftedPrimes s)) a = 1 := by
      subst a
      simp [dilateCoefficient, indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients,
        hb, Nat.mul_div_right b hk0]
    have hs := Finset.single_le_sum (fun j hj => dilate_indicator_nonneg j
      (positiveShiftedPrimes s) a) hk
    simpa only [he, indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, if_pos ha] using hs
  · simp only [indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, if_neg ha]
    exact sum_nonneg (fun k hk => dilate_indicator_nonneg k (positiveShiftedPrimes s) a)

/-- proof of `cor:pisot-prime-shifts`: every subset of a finite
union of positive integer dilates satisfies the same full tail moment,
for every printed exponent.
-/
theorem finite_dilated_shifted_primes_moment (s : ℤ) (hs : s ≠ 0)
    (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k) (A : Set ℕ)
    (hA : A ⊆ finiteDilatedShiftedPrimes s K) {α : ℝ}
    (hα : 0 < α) (hαbound : α < 1/384) :
    HasUniformTailMoment (indicatorCoefficients A) α := by
  have hα1 : α ≤ 1 := by linarith
  have hm := shifted_primes_hasLargeDivisorMoment s hs hα hαbound
  have hsum := HasLargeDivisorMoment.finset_sum K
    (fun k => dilateCoefficient k (indicatorCoefficients (positiveShiftedPrimes s)))
    hα hα1 (fun k hk => HasLargeDivisorMoment.dilate hm hα.le (hK k hk))
  apply (hasUniformTailMoment_iff _ _).mpr
  apply hsum.of_abs_le_mul hα.le zero_le_one
  intro a ha
  have hlo : (0 : ℤ) ≤ indicatorCoefficients A a := by
    dsimp [indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients]
    split_ifs <;> norm_num
  have hhi : (0 : ℤ) ≤ ∑ k ∈ K,
      dilateCoefficient k (indicatorCoefficients (positiveShiftedPrimes s)) a :=
    sum_nonneg (fun k hk => dilate_indicator_nonneg k (positiveShiftedPrimes s) a)
  have hloR : (0 : ℝ) ≤ (indicatorCoefficients A a : ℤ) := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) ≤ ((∑ k ∈ K,
      dilateCoefficient k (indicatorCoefficients (positiveShiftedPrimes s)) a : ℤ) : ℝ) :=
    by exact_mod_cast hhi
  rw [one_mul, abs_of_nonneg hloR, abs_of_nonneg hhiR]
  exact_mod_cast indicator_le_sum_dilates s K hK A hA a

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.zero_hasLargeDivisorMoment
#print axioms LambertDigits.Primes.Shifted.HasLargeDivisorMoment.finset_sum
#print axioms LambertDigits.Primes.Shifted.dilate_indicator_nonneg
#print axioms LambertDigits.Primes.Shifted.indicator_le_sum_dilates
#print axioms LambertDigits.Primes.Shifted.finite_dilated_shifted_primes_moment
