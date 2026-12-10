import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ExponentSplit
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallProfile

/-!
# Additive small-prime profiles for omega and Omega

The capped residue representative is allowed to be zero.  Both actual
small-prime exponents are recovered outside the named overflow event.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

def cappedSmallDistinctCount (T : ℕ) (e : ℕ → ℕ) (a : ℕ) : ℕ :=
  ((smallPrimeWindow T).filter (fun p => 0 < cappedValuation p (e p) a)).card

def cappedSmallTotalCount (T : ℕ) (e : ℕ → ℕ) (a : ℕ) : ℕ :=
  ∑ p ∈ smallPrimeWindow T, cappedValuation p (e p) a

theorem smallPrimeSet_eq_positive_factorization {m T : ℕ} (hm : m ≠ 0) :
    smallPrimeSet m T = (smallPrimeWindow T).filter (fun p => 0 < m.factorization p) := by
  ext p
  simp only [smallPrimeSet, mem_filter, mem_smallPrimeWindow,
    Nat.mem_primeFactors_of_ne_zero hm]
  constructor
  · rintro ⟨⟨hp, hd⟩, hT⟩
    exact ⟨⟨hp, hT⟩, (hp.dvd_iff_one_le_factorization hm).mp hd⟩
  · rintro ⟨⟨hp, hT⟩, hv⟩
    exact ⟨⟨hp, (hp.dvd_iff_one_le_factorization hm).mpr hv⟩, hT⟩

theorem smallTotalCount_eq_window_sum {m T : ℕ} (hm : m ≠ 0) :
    smallTotalCount m T = ∑ p ∈ smallPrimeWindow T, m.factorization p := by
  unfold smallTotalCount
  rw [smallPrimeSet_eq_positive_factorization hm, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hv : 0 < m.factorization p
  · rw [if_pos hv]
  · rw [if_neg hv]
    omega

theorem smallDistinctCount_eq_capped {T Q m a : ℕ} {e : ℕ → ℕ}
    (hm : m ≠ 0) (hQ : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q m a)
    (hno : NoSmallOverflow T e m) :
    smallDistinctCount m T = cappedSmallDistinctCount T e a := by
  unfold smallDistinctCount cappedSmallDistinctCount
  rw [smallPrimeSet_eq_positive_factorization hm]
  congr 1
  apply filter_congr
  intro p hp
  rw [small_factorization_eq_capped hm hQ hmod hno p hp]

theorem smallTotalCount_eq_capped {T Q m a : ℕ} {e : ℕ → ℕ}
    (hm : m ≠ 0) (hQ : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q m a)
    (hno : NoSmallOverflow T e m) :
    smallTotalCount m T = cappedSmallTotalCount T e a := by
  rw [smallTotalCount_eq_window_sum hm]
  exact sum_congr rfl (fun p hp => small_factorization_eq_capped hm hQ hmod hno p hp)

theorem omega_split_on_progression {n a j T z Q : ℕ} {e : ℕ → ℕ} {d : Finset ℕ}
    (hnj : n + j ≠ 0) (hQ : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q n a)
    (hno : NoSmallOverflow T e (n + j)) (hTz : T ≤ z)
    (hreg : regularAbove (n + j) T)
    (hd : exactCore (middleWindow T z) (n + j) = some d) :
    ArithmeticFunction.cardDistinctFactors (n + j) =
      cappedSmallDistinctCount T e (a + j) + d.card + (farFactors (n + j) z).card := by
  rw [omega_split_exactCore hnj hTz hreg hd,
    smallDistinctCount_eq_capped hnj hQ (hmod.add_right j) hno]

theorem Omega_split_on_progression {n a j T z Q : ℕ} {e : ℕ → ℕ} {d : Finset ℕ}
    (hnj : n + j ≠ 0) (hQ : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q n a)
    (hno : NoSmallOverflow T e (n + j)) (hTz : T ≤ z)
    (hreg : regularAbove (n + j) T)
    (hd : exactCore (middleWindow T z) (n + j) = some d) :
    ArithmeticFunction.cardFactors (n + j) =
      cappedSmallTotalCount T e (a + j) + d.card + (farFactors (n + j) z).card := by
  rw [Omega_split_exactCore hnj hTz hreg hd,
    smallTotalCount_eq_capped hnj hQ (hmod.add_right j) hno]

end LambertDigits.Digits.Foundation.Resonant
