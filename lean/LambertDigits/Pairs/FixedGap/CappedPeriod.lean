import LambertDigits.Pairs.FixedGap.Definitions
import Mathlib.Data.Nat.ModEq

/-!
# Literal capped valuations modulo Q

The zero class has cap k_p. This makes periodicity valid already modulo
p^k_p, with no extra prime power inserted into the model period.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), the cap is exactly
the number of true divisibility tests p^v | n with 1 ≤ v ≤ k_p. -/
theorem cappedValuationCard (u : ℝ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    cappedValuation u p n =
      ((Icc 1 (valuationCap u p)).filter (fun v => p ^ v ∣ n)).card := by
  by_cases hn : n = 0
  · subst n
    simp [cappedValuation]
  · have hset : (Icc 1 (valuationCap u p)).filter (fun v => p ^ v ∣ n) =
        Icc 1 (min (n.factorization p) (valuationCap u p)) := by
      ext v
      simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hn, le_min_iff]
      omega
    rw [hset]
    simp [cappedValuation, hn]

/-- Paper: app:proof-single-gap (Appendix C.2), every local cap
power is one of the factors of the literal model period. -/
theorem capPowerDvdModelPeriod {u : ℝ} {p : ℕ} (hp : p ∈ smallPrimes u) :
    p ^ valuationCap u p ∣ modelPeriod u :=
  dvd_prod_of_mem (fun p => p ^ valuationCap u p) hp

/-- Paper: app:proof-single-gap (Appendix C.2), capped valuations
are periodic with the exact modulus used in Q. -/
theorem cappedValuationModEq {u : ℝ} {p m n : ℕ}
    (hp : p ∈ smallPrimes u) (hmod : Nat.ModEq (modelPeriod u) m n) :
    cappedValuation u p m = cappedValuation u p n := by
  have hpPrime : p.Prime := (mem_filter.mp hp).2
  rw [cappedValuationCard u hpPrime, cappedValuationCard u hpPrime]
  congr 1
  apply filter_congr
  intro v hv
  exact hmod.dvd_iff ((pow_dvd_pow p (mem_Icc.mp hv).2).trans (capPowerDvdModelPeriod hp))

/-- Paper: app:proof-single-gap (Appendix C.2), the total capped
valuation has the same exact period Q. -/
theorem cappedValuationTotalModEq {u : ℝ} {m n : ℕ}
    (hmod : Nat.ModEq (modelPeriod u) m n) :
    cappedValuationTotal u m = cappedValuationTotal u n := by
  apply sum_congr rfl
  intro p hp
  exact cappedValuationModEq hp hmod

/-- Paper: lem:sg-progressions (Lemma C.2), the recorded exponent
κ_Q is constant on every residue class modulo the stated Q. -/
theorem recordedExponentModEq {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    {u : ℝ} {m n : ℕ} (hmod : Nat.ModEq (modelPeriod u) m n) :
    recordedExponent d u m = recordedExponent d u n := by
  unfold recordedExponent
  rw [cappedValuationTotalModEq hmod]
  split_ifs
  · apply sum_congr rfl
    intro p hp
    rw [cappedValuationModEq hp hmod]
  · rfl

/-- Paper: lem:sg-progressions (Lemma C.2), periodicity of the
actual recorded exponent, including the zero residue. -/
theorem recordedExponentPeriodic {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (u : ℝ) : Function.Periodic (recordedExponent d u) (modelPeriod u) := by
  intro n
  apply recordedExponentModEq
  simp [Nat.ModEq]

/-- Paper: app:proof-single-gap (Appendix C.2), the cap is the true
valuation whenever the explicitly removed high-power event fails. -/
theorem cappedValuationEqFactorization {u : ℝ} {p n : ℕ}
    (hp : p.Prime) (hn : n ≠ 0) (hno : ¬p ^ valuationCap u p ∣ n) :
    cappedValuation u p n = n.factorization p := by
  have hv : n.factorization p < valuationCap u p :=
    lt_of_not_ge (fun h => hno ((hp.pow_dvd_iff_le_factorization hn).mpr h))
  simp [cappedValuation, hn, min_eq_left hv.le]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.recordedExponentPeriodic
