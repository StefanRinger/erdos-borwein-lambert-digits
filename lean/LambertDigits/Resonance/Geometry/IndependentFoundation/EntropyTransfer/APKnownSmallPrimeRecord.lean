import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APSmallPrimeTails
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APCountNormalization

/-!
# The literal residue-known and capped small-prime record

Only primes in the fixed small interval are capped; composite indices
are known zero. A noncapped prime valuation is fixed by the residue,
even when that residue is zero. A capped valuation is its true modulus
valuation plus its actual unbounded Nat residual. For each fixed ambient
offset, the average number of capped primes is the exact reciprocal
prime-power sum, hence at most pi(D)/D under the stated modulus cutoff.
The offset is fixed while averaging over residues.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

abbrev ActualSmallPrimeIndex (D : ℕ) := ↥(Icc 2 D)

def actualCappedSmallPrimes (D Q a offset : ℕ) : Finset (ActualSmallPrimeIndex D) :=
  univ.filter fun p => p.val.Prime ∧ p.val^(Q.factorization p.val) ∣ a+offset

def actualKnownSmallValuation (D Q a offset : ℕ) (p : ActualSmallPrimeIndex D) : ℕ :=
  if p.val.Prime then cappedValuation p.val (Q.factorization p.val) (a+offset) else 0

def actualSmallValuationResidual (D Q offset n : ℕ) (p : ActualSmallPrimeIndex D) : ℕ :=
  (n+offset).factorization p.val-Q.factorization p.val

theorem actual_smallValuation_known {N Q D a offset n : ℕ} (hQ : 0 < Q)
    (hn : n ∈ apClass N Q a) (p : ActualSmallPrimeIndex D)
    (hp : p ∉ actualCappedSmallPrimes D Q a offset) :
    (n+offset).factorization p.val = actualKnownSmallValuation D Q a offset p := by
  have hn0 : n+offset ≠ 0 := by
    have hi := mem_Ioc.mp (mem_filter.mp hn).1
    omega
  have hmod := ((mem_filter.mp hn).2).add_right offset
  by_cases hprime : p.val.Prime
  · have hnoa : ¬p.val^(Q.factorization p.val) ∣ a+offset := by
      intro h
      exact hp (mem_filter.mpr ⟨mem_univ _, hprime, h⟩)
    have he : 0 < Q.factorization p.val := by
      by_contra h
      have hz : Q.factorization p.val = 0 := by omega
      simp only [hz, pow_zero, one_dvd] at hnoa
      exact hnoa trivial
    have hpowQ : p.val^(Q.factorization p.val) ∣ Q :=
      (hprime.pow_dvd_iff_le_factorization hQ.ne').mpr le_rfl
    have hnon : ¬p.val^(Q.factorization p.val) ∣ n+offset :=
      fun h => hnoa ((hmod.dvd_iff hpowQ).mp h)
    rw [actualKnownSmallValuation, if_pos hprime]
    exact factorization_eq_capped_of_modEq hprime hn0 he hnon hpowQ hmod
  · rw [Nat.factorization_eq_zero_of_not_prime _ hprime,
      actualKnownSmallValuation, if_neg hprime]

theorem actual_smallValuation_capped {N Q D a offset n : ℕ} (hQ : 0 < Q)
    (hn : n ∈ apClass N Q a) (p : ActualSmallPrimeIndex D)
    (hp : p ∈ actualCappedSmallPrimes D Q a offset) :
    (n+offset).factorization p.val =
      Q.factorization p.val+actualSmallValuationResidual D Q offset n p := by
  obtain ⟨_, hprime, hdiva⟩ := mem_filter.mp hp
  have hn0 : n+offset ≠ 0 := by
    have hi := mem_Ioc.mp (mem_filter.mp hn).1
    omega
  have hpowQ : p.val^(Q.factorization p.val) ∣ Q :=
    (hprime.pow_dvd_iff_le_factorization hQ.ne').mpr le_rfl
  have hmod := ((mem_filter.mp hn).2).add_right offset
  have hdivn := (hmod.dvd_iff hpowQ).mpr hdiva
  have hle := (hprime.pow_dvd_iff_le_factorization hn0).mp hdivn
  unfold actualSmallValuationResidual
  omega

/-- This is the actual Nat residual mean in one original AP sample. -/
theorem actual_smallValuationResidual_mean_le {N Q D a offset X : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (p : ActualSmallPrimeIndex D)
    (hp : p ∈ actualCappedSmallPrimes D Q a offset)
    (hX : ∀ n ∈ apClass N Q a, n+offset ≤ X) :
    apMean N Q a (fun n => (actualSmallValuationResidual D Q offset n p : ℝ)) ≤
      1/((p.val : ℝ)-1)+2*(Nat.log 2 X : ℝ)/(apClass N Q a).card := by
  have hprime := (mem_filter.mp hp).2.1
  have h := ap_valuationResidualExpectation_le hQ hN hprime a offset X hX
  rw [apSample_expectation] at h
  exact h

/-- A common bound uniform in the residue and the actual capped prime. -/
theorem actual_smallValuationResidual_mean_le_uniform {N Q D a offset X : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (p : ActualSmallPrimeIndex D)
    (hp : p ∈ actualCappedSmallPrimes D Q a offset)
    (hX : ∀ n ∈ apClass N Q a, n+offset ≤ X) :
    apMean N Q a (fun n => (actualSmallValuationResidual D Q offset n p : ℝ)) ≤
      1+4*(Q : ℝ)*(Nat.log 2 X : ℝ)/N := by
  have hh := actual_smallValuationResidual_mean_le hQ hN p hp hX
  have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
  have hrec : 1/((p.val : ℝ)-1) ≤ 1 :=
    (div_le_one (by linarith : (0 : ℝ) < p.val-1)).mpr (by linarith)
  have hbound := mul_le_mul_of_nonneg_left (apClass_inv_card_le hQ hN a)
    (show (0 : ℝ) ≤ 2*(Nat.log 2 X : ℝ) by positivity)
  have herr : 2*(Nat.log 2 X : ℝ)/(apClass N Q a).card ≤
      4*(Q : ℝ)*(Nat.log 2 X : ℝ)/N := by
    calc
      _ = 2*(Nat.log 2 X : ℝ)*(1/(apClass N Q a).card) := by ring
      _ ≤ 2*(Nat.log 2 X : ℝ)*(2*(Q : ℝ)/N) := hbound
      _ = _ := by ring
  exact hh.trans (add_le_add hrec herr)

/-- Translation of one fixed ambient offset preserves the exact residue
mean. This is not a statement about a residue-dependent ceiling offset. -/
theorem mean_range_shifted_dvd_indicator {Q q : ℕ} (hQ : 0 < Q) (hq : 0 < q)
    (hqQ : q ∣ Q) (offset : ℕ) :
    (∑ a ∈ range Q, if q ∣ a+offset then (1 : ℝ) else 0)/(Q : ℝ) = 1/q := by
  have hperiod : ∀ a, (if q ∣ a+Q then (1 : ℝ) else 0) = if q ∣ a then 1 else 0 := by
    intro a
    have hm : Nat.ModEq Q (a+Q) a := by simp [Nat.ModEq]
    simp only [hm.dvd_iff hqQ]
  rw [sum_periodic_block Q (fun a => if q ∣ a then (1 : ℝ) else 0) hperiod offset]
  have hm := mean_range_dvd_indicator hQ hq hqQ
  simpa only [div_eq_mul_inv, one_div, mul_comm, one_mul, mul_one] using hm

theorem smallPrimeWindow_eq_filter_Icc (D : ℕ) :
    smallPrimeWindow D = (Icc 2 D).filter Nat.Prime := by
  ext p
  simp only [mem_smallPrimeWindow, mem_filter, mem_Icc]
  constructor
  · intro hp
    exact ⟨⟨hp.1.two_le, hp.2⟩, hp.1⟩
  · exact fun hp => ⟨hp.2, hp.1.2⟩

/-- Exact cap-cardinality average; composite coordinates contribute zero. -/
theorem mean_actualCappedSmallPrimes_eq {Q D : ℕ} (hQ : 0 < Q) (offset : ℕ) :
    (∑ a ∈ range Q, ((actualCappedSmallPrimes D Q a offset).card : ℝ))/(Q : ℝ) =
      ∑ p ∈ smallPrimeWindow D, 1/((p^Q.factorization p : ℕ) : ℝ) := by
  have hcard : ∀ a, ((actualCappedSmallPrimes D Q a offset).card : ℝ) =
      ∑ p : ActualSmallPrimeIndex D, if p.val.Prime then
        (if p.val^Q.factorization p.val ∣ a+offset then (1 : ℝ) else 0) else 0 := by
    intro a
    simp only [actualCappedSmallPrimes, card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    apply sum_congr rfl
    intro p _
    by_cases hprime : p.val.Prime <;> simp only [hprime, true_and, false_and, if_true, if_false]
  simp_rw [hcard]
  rw [sum_comm, sum_div]
  calc
    _ = ∑ p : ActualSmallPrimeIndex D,
        if p.val.Prime then 1/((p.val^Q.factorization p.val : ℕ) : ℝ) else 0 := by
      apply sum_congr rfl
      intro p _
      by_cases hprime : p.val.Prime
      · simp only [if_pos hprime]
        exact mean_range_shifted_dvd_indicator hQ (pow_pos hprime.pos _)
          ((hprime.pow_dvd_iff_le_factorization hQ.ne').mpr le_rfl) offset
      · simp only [if_neg hprime, sum_const_zero, zero_div]
    _ = _ := by
      change (∑ p : ↥(Icc 2 D),
        (fun p : ℕ => if p.Prime then 1/((p^Q.factorization p : ℕ) : ℝ) else 0) p) = _
      rw [sum_coe_sort (Icc 2 D)
        (fun p : ℕ => if p.Prime then 1/((p^Q.factorization p : ℕ) : ℝ) else 0),
        smallPrimeWindow_eq_filter_Icc, sum_filter]

/-- The actual prime count pi(D), rather than the number of all integer
indices, controls the average number of uncoded residual coordinates. -/
theorem mean_actualCappedSmallPrimes_le {Q D : ℕ} (hQ : 0 < Q) (hD : 0 < D)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p^Q.factorization p) (offset : ℕ) :
    (∑ a ∈ range Q, ((actualCappedSmallPrimes D Q a offset).card : ℝ))/(Q : ℝ) ≤
      ((smallPrimeWindow D).card : ℝ)/D := by
  rw [mean_actualCappedSmallPrimes_eq hQ]
  calc
    _ ≤ ∑ _p ∈ smallPrimeWindow D, 1/(D : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le (by exact_mod_cast hD)
        (by exact_mod_cast hcut p hp)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Finite Fubini for all fixed ambient offsets, with no assumption of
independence between their arithmetic records. -/
theorem mean_sum_actualCappedSmallPrimes_le {Q D : ℕ} (hQ : 0 < Q) (hD : 0 < D)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p^Q.factorization p) (T : Finset ℕ) :
    (∑ a ∈ range Q, ∑ offset ∈ T,
      ((actualCappedSmallPrimes D Q a offset).card : ℝ))/(Q : ℝ) ≤
      (T.card : ℝ)*((smallPrimeWindow D).card : ℝ)/D := by
  rw [sum_comm, sum_div]
  have hh := sum_le_sum (s := T) (fun offset _ => mean_actualCappedSmallPrimes_le hQ hD hcut offset)
  simpa only [sum_const, nsmul_eq_mul, mul_div_assoc] using hh

end
end LambertDigits.Digits.Foundation.EntropyTransfer
