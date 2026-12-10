import LambertDigits.Collision.TestFunctions
import LambertDigits.Collision.GlobalEvent
import LambertDigits.Digits.Laws.MarksDensitiesExistence
import Mathlib.Data.Nat.Prime.Factorial

/-! # The marked prime decomposition at the actual exponent v₂(τ(n))

The existing periodic mark from
Lemma suffices for the binary specialization. Its modulus is
`(P!)^(2P+2)`; outside the large square divisor event it is exact.
The outer exponent remainder is bounded directly by the outer Ω count.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Collision

theorem vTau_eq_primeFactors_sum (n : ℕ) :
    LambertDigits.Digits.Laws.vTau n = ∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p + 1) := by
  by_cases hn : n = 0
  · subst n
    simp [LambertDigits.Digits.Laws.vTau, LambertDigits.Digits.Foundation.BinaryObstruction.tau]
  unfold LambertDigits.Digits.Laws.vTau LambertDigits.Digits.Foundation.BinaryObstruction.tau
  rw [Nat.card_divisors hn]
  have h := Nat.factorization_prod_apply (p := 2) (S := n.primeFactors)
    (g := fun p => n.factorization p + 1) (fun p hp => Nat.succ_ne_zero _)
  simpa only [Nat.factorization_def _ Nat.prime_two] using h

/-- The actual contribution of primes outside the middle window. -/
def tauOutsideExponent (X u : ℝ) (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.filter (fun p => p ∈ outsidePrimes X u),
    padicValNat 2 (n.factorization p + 1)

theorem tau_outside_exponent_le_omega (X u : ℝ) (n : ℕ) :
    tauOutsideExponent X u n ≤ OmegaIn (outsidePrimes X u) n := by
  unfold tauOutsideExponent OmegaIn
  exact sum_le_sum (fun p hp => padicValNat_two_succ_le _)

theorem factorization_eq_one_of_no_large_square {K n p : ℕ} (hn : n ≠ 0)
    (hp : p ∈ n.primeFactors) (hK : K < p) (hgood : ¬LambertDigits.Digits.Laws.HasLargeSquare K n) :
    n.factorization p = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < n.factorization p :=
    hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hlt : n.factorization p < 2 := by
    by_contra h
    exact hgood ⟨p, hK, (hprime.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩
  omega

theorem v_tau_mean_outside {X u : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hgood : ¬LambertDigits.Digits.Laws.HasLargeSquare (P X) n) :
    LambertDigits.Digits.Laws.vTau n = meanCount X u n + tauOutsideExponent X u n := by
  rw [vTau_eq_primeFactors_sum]
  have hmid : (∑ p ∈ n.primeFactors.filter
      (fun p => P X < p ∧ (p : ℝ) ≤ meanBound X u),
      padicValNat 2 (n.factorization p + 1)) = meanCount X u n := by
    unfold meanCount
    calc
      _ = ∑ _p ∈ n.primeFactors.filter
          (fun p => P X < p ∧ (p : ℝ) ≤ meanBound X u), (1 : ℕ) := by
        apply sum_congr rfl
        intro p hp
        have hpf := mem_filter.mp hp
        rw [factorization_eq_one_of_no_large_square hn hpf.1 hpf.2.1 hgood]
        norm_num
      _ = _ := by simp
  have hsplit := sum_filter_add_sum_filter_not n.primeFactors
    (fun p => P X < p ∧ (p : ℝ) ≤ meanBound X u)
    (fun p => padicValNat 2 (n.factorization p + 1))
  rw [hmid] at hsplit
  simpa only [tauOutsideExponent, outsidePrimes, Set.mem_setOf_eq,
    not_and_or, not_lt, not_le] using hsplit.symm

theorem markU_eq_periodicMark_at_P {X : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hgood : ¬LambertDigits.Digits.Laws.HasLargeSquare (P X) n) :
    LambertDigits.Digits.Laws.markU n = LambertDigits.Digits.Laws.periodicMark (P X) n :=
  LambertDigits.Digits.Laws.markU_eq_periodicMark_of_no_large_square hn hgood

/-- All selected middle primes are coprime to the actual periodic
mark modulus. -/
theorem prime_coprime_markPeriod {K p : ℕ} (hp : p.Prime) (hK : K < p) :
    Nat.Coprime p (LambertDigits.Digits.Laws.markPeriod K) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  have hf : p ∣ K.factorial := hp.dvd_of_dvd_pow hdiv
  have hle : p ≤ K := hp.dvd_factorial.mp hf
  omega

def tauGlobalGood (X u : ℝ) (n : ℕ) : Prop :=
  ∀ b ∈ range (H X + 1),
    ¬LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) ∧ tauOutsideExponent X u (n + b) ≤ w X

def tauRemainderCap (X u : ℝ) (n : ℕ) : ℕ := min (tauOutsideExponent X u n) (w X)

def tauRestDelta (X u : ℝ) (n b : ℕ) : ℝ :=
  (tauRemainderCap X u (n + b) : ℝ) - (tauRemainderCap X u n : ℝ)

theorem tauRestDelta_abs_le (X u : ℝ) (n b : ℕ) :
    |tauRestDelta X u n b| ≤ (w X : ℝ) := by
  have hn : (tauRemainderCap X u n : ℝ) ≤ w X := by
    exact_mod_cast (min_le_right (tauOutsideExponent X u n) (w X))
  have hnb : (tauRemainderCap X u (n + b) : ℝ) ≤ w X := by
    exact_mod_cast (min_le_right (tauOutsideExponent X u (n + b)) (w X))
  have hn0 : (0 : ℝ) ≤ tauRemainderCap X u n := Nat.cast_nonneg _
  have hnb0 : (0 : ℝ) ≤ tauRemainderCap X u (n + b) := Nat.cast_nonneg _
  unfold tauRestDelta
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem v_tau_difference_on_tau_global_good {X u : ℝ} {n b : ℕ} (hn : 0 < n)
    (hg : tauGlobalGood X u n) (hb : b ≤ H X) :
    (LambertDigits.Digits.Laws.vTau (n + b) : ℝ) - (LambertDigits.Digits.Laws.vTau n : ℝ) - (b : ℝ) =
      ((meanCount X u (n + b) : ℝ) - (meanCount X u n : ℝ) - (b : ℝ)) +
        tauRestDelta X u n b := by
  have hgb := hg b (mem_range.mpr (by omega))
  have hg0 := hg 0 (mem_range.mpr (by omega))
  simp only [Nat.add_zero] at hg0
  rw [v_tau_mean_outside (by omega : n + b ≠ 0) hgb.1,
    v_tau_mean_outside (by omega : n ≠ 0) hg0.1]
  simp only [Nat.cast_add, tauRestDelta, tauRemainderCap,
    min_eq_left hgb.2, min_eq_left hg0.2]
  ring

#print axioms v_tau_mean_outside
#print axioms prime_coprime_markPeriod
#print axioms v_tau_difference_on_tau_global_good

end LambertDigits.Collision
