
import LambertDigits.Resonance.Natural.Examples
import LambertDigits.Resonance.ZeroBlocks.FilterCoefficients
import LambertDigits.Pisot.Transfer.LambertIdentity

/-! # The actual odd-divisor coefficient of Corollary

The two-adic divisor identities identify the coefficient as the
literal divisor sum, including the divisor one and with value zero at zero.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Pisot.Transfer

def oddDivisorSum (n : ℕ) : ℤ :=
  LambertDigits.Pisot.Geometry.fullDivisorSum (fun d => if Odd d then 1 else 0) n

theorem oddDivisorSum_eq_card (n : ℕ) :
    oddDivisorSum n = ((n.divisors.filter (fun d => Odd d)).card : ℤ) := by
  classical
  simp [oddDivisorSum, LambertDigits.Pisot.Geometry.fullDivisorSum]

theorem even_divisors_card {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) :
    (n.divisors.filter (fun d => 2 ∣ d)).card = (n / 2).divisors.card := by
  classical
  have hn2 : 0 < n / 2 := Nat.div_pos (Nat.le_of_dvd hn h2) (by norm_num)
  have hset : n.divisors.filter (fun d => 2 ∣ d) =
      (n / 2).divisors.image (fun d => 2 * d) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdn, hd2⟩ := mem_filter.mp hd
      apply mem_image.mpr
      refine ⟨d / 2, Nat.mem_divisors.mpr ⟨?_, hn2.ne'⟩,
        Nat.mul_div_cancel' hd2⟩
      apply (Nat.dvd_div_iff_mul_dvd h2).mpr
      rw [Nat.mul_div_cancel' hd2]
      exact (Nat.mem_divisors.mp hdn).1
    · intro hd
      obtain ⟨e, he, rfl⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.dvd_div_iff_mul_dvd h2).mp (Nat.mem_divisors.mp he).1, hn.ne'⟩,
        ⟨e, rfl⟩⟩
  rw [hset]
  exact card_image_of_injective _ (by
    intro a b hab
    change 2 * a = 2 * b at hab
    omega)

/-- The finite divisor partition, including its exact even-divisor bijection. -/
theorem oddDivisorSum_add_even_tau (n : ℕ) :
    oddDivisorSum n + (if 2 ∣ n then LambertDigits.Resonance.ZeroBlocks.tauCoefficients (n / 2) else 0) =
      LambertDigits.Resonance.ZeroBlocks.tauCoefficients n := by
  classical
  by_cases hn0 : n = 0
  · simp [hn0, oddDivisorSum, LambertDigits.Pisot.Geometry.fullDivisorSum,
      LambertDigits.Resonance.ZeroBlocks.tauCoefficients, LambertDigits.Digits.Foundation.BinaryObstruction.tau]
  have hfilter : n.divisors.filter (fun d => ¬ Odd d) =
      n.divisors.filter (fun d => 2 ∣ d) := by
    ext d
    simp only [mem_filter, Nat.not_odd_iff_even, even_iff_two_dvd]
  have heven : ((n.divisors.filter (fun d => ¬ Odd d)).card : ℤ) =
      if 2 ∣ n then LambertDigits.Resonance.ZeroBlocks.tauCoefficients (n / 2) else 0 := by
    rw [hfilter]
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2, even_divisors_card (Nat.pos_of_ne_zero hn0) h2]
      rfl
    · rw [if_neg h2]
      have hempty : n.divisors.filter (fun d => 2 ∣ d) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro d hd hd2
        exact h2 (hd2.trans (Nat.mem_divisors.mp hd).1)
      simp only [hempty, card_empty, Int.natCast_zero]
  rw [oddDivisorSum_eq_card, ← heven]
  have hcard := card_filter_add_card_filter_not (s := n.divisors) (fun d => Odd d)
  change ((n.divisors.filter (fun d => Odd d)).card : ℤ) +
    ((n.divisors.filter (fun d => ¬ Odd d)).card : ℤ) = (n.divisors.card : ℤ)
  exact_mod_cast hcard

theorem oddDivisorSum_eq_oddDivisorProduct {n : ℕ} (hn : 0 < n) :
    oddDivisorSum n = LambertDigits.Binary.oddDivisorProduct n := by
  have hsum := oddDivisorSum_add_even_tau n
  rw [LambertDigits.Binary.tauCoefficients_eq_two_factor hn] at hsum
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2, LambertDigits.Binary.tauCoefficients_half_eq hn h2] at hsum
    nlinarith
  · rw [if_neg h2, add_zero] at hsum
    simpa only [Nat.factorization_eq_zero_of_not_dvd h2, Int.natCast_zero,
      zero_add, one_mul] using hsum

def oddDivisorData : LambertDigits.Resonance.ZeroBlocks.MStarData 2 :=
  { LambertDigits.Resonance.ZeroBlocks.coprimeTauData 2 with
    H := fun _ _ => 1
    H_zero := by intros; norm_num
    H_growth := by
      intro p hp v
      change |((1 : ℤ) : ℝ)| ≤ (1 : ℝ) * 2 ^ v
      simp only [Int.cast_one, abs_one, one_mul]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) }

/-- The paper's exceptional factor H_2(v)=1, with every odd prime active. -/
theorem oddDivisorSum_isMStar : LambertDigits.Resonance.ZeroBlocks.IsMStar 2 oddDivisorSum := by
  classical
  refine ⟨oddDivisorData, fun n hn => ?_⟩
  rw [oddDivisorSum_eq_oddDivisorProduct hn]
  simp [oddDivisorData, LambertDigits.Resonance.ZeroBlocks.MStarData.coeff,
    LambertDigits.Resonance.ZeroBlocks.coprimeTauData, LambertDigits.Binary.oddDivisorProduct,
    Nat.prime_two.primeFactors, Finset.sdiff_singleton_eq_erase]

theorem oddDivisorSum_nonneg (n : ℕ) : 0 ≤ oddDivisorSum n := by
  rw [oddDivisorSum_eq_card]
  exact Int.natCast_nonneg _

theorem oddDivisorSum_abs_le (n : ℕ) : |(oddDivisorSum n : ℝ)| ≤ (n : ℝ) := by
  rw [oddDivisorSum_eq_card]
  simp only [Int.cast_natCast]
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact_mod_cast (card_le_card (filter_subset (fun d => Odd d) n.divisors)).trans
    (Nat.card_divisors_le_self n)

theorem hasSum_betaSeries_oddDivisorSum {β : ℝ} (hβ : 1 < β) :
    HasSum (fun n : ℕ => (oddDivisorSum (n + 1) : ℝ) / β ^ (n + 1))
      (LambertDigits.Pisot.Geometry.betaSeries β oddDivisorSum) :=
  LambertDigits.Pisot.Geometry.hasSum_betaSeries_of_linear_bound (C := 1) hβ
    (fun n _ => by simpa only [one_mul] using oddDivisorSum_abs_le n)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.oddDivisorSum_add_even_tau
#print axioms LambertDigits.Pisot.Transfer.oddDivisorSum_isMStar
#print axioms LambertDigits.Pisot.Transfer.hasSum_betaSeries_oddDivisorSum
