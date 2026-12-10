import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.GeneralGRecordCompression
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteEntropy

/-!
# Actual arithmetic excess means as literal divisibility-event sums

For a prime p and nonzero n, the repeated excess v_p(n)-1 is the number
of prime powers p^r dividing n with r≥2. Under an explicit finite valuation
cap the identity is a finite sum. We sum this identity against the actual
arithmetic Sample weights, retaining arbitrary affine offsets and all
original event masses. No independence or probability estimate is used.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

theorem factorization_excess_eq_divisibility_sum {p n L : ℕ}
    (hp : p.Prime) (hn : n ≠ 0) (hcap : n.factorization p ≤ L) :
    n.factorization p-1 = ∑ r ∈ Icc 2 L, (if p^r ∣ n then 1 else 0) := by
  simp_rw [hp.pow_dvd_iff_le_factorization hn]
  rw [← card_filter]
  have hset : (Icc 2 L).filter (fun r => r ≤ n.factorization p) =
      Icc 2 (n.factorization p) := by
    ext r
    simp only [mem_filter, mem_Icc]
    omega
  rw [hset, Nat.card_Icc]
  omega

theorem factorization_excess_cast_eq_divisibility_sum {p n L : ℕ}
    (hp : p.Prime) (hn : n ≠ 0) (hcap : n.factorization p ≤ L) :
    ((n.factorization p-1 : ℕ) : ℝ) =
      ∑ r ∈ Icc 2 L, (if p^r ∣ n then (1 : ℝ) else 0) := by
  exact_mod_cast factorization_excess_eq_divisibility_sum hp hn hcap

namespace Sample

variable {Ω ι : Type*} [DecidableEq ι] (S : Sample Ω)

/-- The original finite arithmetic event, with its actual weights. -/
def arithmeticDivisibilityMass (f : Ω → ℕ) (q : ℕ) : ℝ :=
  ∑ ω ∈ S.s with q ∣ f ω, S.w ω

def actualExcessExpectation (f : Ω → ℕ) (P : Finset ℕ) : ℝ :=
  S.expectation fun ω => ((∑ p ∈ P, ((f ω).factorization p-1) : ℕ) : ℝ)

theorem expectation_finset_sum_exact (T : Finset ι) (f : ι → Ω → ℝ) :
    S.expectation (fun ω => ∑ i ∈ T, f i ω) =
      ∑ i ∈ T, S.expectation (f i) := by
  simp only [expectation, mul_sum]
  exact sum_comm

theorem arithmeticDivisibilityMass_eq_indicator (f : Ω → ℕ) (q : ℕ) :
    S.arithmeticDivisibilityMass f q = S.expectation (fun ω => if q ∣ f ω then 1 else 0) := by
  simp only [arithmeticDivisibilityMass, expectation, sum_filter, mul_ite, mul_one, mul_zero]

/-- Exact finite Fubini, on the actual original arithmetic sample. -/
theorem actualExcessExpectation_eq_divisibility_sum (f : Ω → ℕ) (P : Finset ℕ) (L : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hn : ∀ ω ∈ S.s, f ω ≠ 0)
    (hcap : ∀ ω ∈ S.s, ∀ p ∈ P, (f ω).factorization p ≤ L) :
    S.actualExcessExpectation f P =
      ∑ p ∈ P, ∑ r ∈ Icc 2 L, S.arithmeticDivisibilityMass f (p^r) := by
  have hpoint : ∀ ω ∈ S.s,
      ((∑ p ∈ P, ((f ω).factorization p-1) : ℕ) : ℝ) =
        ∑ p ∈ P, ∑ r ∈ Icc 2 L, (if p^r ∣ f ω then (1 : ℝ) else 0) := by
    intro ω hω
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro p hp
    exact factorization_excess_cast_eq_divisibility_sum (hprime p hp) (hn ω hω)
      (hcap ω hω p hp)
  calc
    S.actualExcessExpectation f P =
        S.expectation (fun ω => ∑ p ∈ P, ∑ r ∈ Icc 2 L,
          (if p^r ∣ f ω then (1 : ℝ) else 0)) := by
      unfold actualExcessExpectation expectation
      apply sum_congr rfl
      intro ω hω
      dsimp only
      rw [hpoint ω hω]
    _ = _ := by
      rw [S.expectation_finset_sum_exact]
      apply sum_congr rfl
      intro p hp
      rw [S.expectation_finset_sum_exact]
      apply sum_congr rfl
      intro r hr
      exact (S.arithmeticDivisibilityMass_eq_indicator f (p^r)).symm

theorem actualAffineExcessExpectation_eq_divisibility_sum
    (n : Ω → ℕ) (offset : ℕ) (P : Finset ℕ) (L : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hn : ∀ ω ∈ S.s, n ω+offset ≠ 0)
    (hcap : ∀ ω ∈ S.s, ∀ p ∈ P, (n ω+offset).factorization p ≤ L) :
    S.actualExcessExpectation (fun ω => n ω+offset) P =
      ∑ p ∈ P, ∑ r ∈ Icc 2 L,
        (∑ ω ∈ S.s with p^r ∣ n ω+offset, S.w ω) :=
  S.actualExcessExpectation_eq_divisibility_sum (fun ω => n ω+offset) P L hprime hn hcap

/-- The same exact mean is the actual colored code length used by the
proved variable-length entropy estimate. -/
theorem actualGeneralGCodeLength_expectation (f : Ω → ℕ) (P inside : Finset ℕ) :
    S.expectation (fun ω =>
      ((generalGCoefficientRecord P inside (f ω).factorization).coloredExcess.codeLength : ℝ)) =
      S.actualExcessExpectation f P := by
  simp only [generalG_coloredExcess_codeLength, actualExcessExpectation]

theorem actualGeneralGCodeLength_expectation_eq_divisibility_sum
    (f : Ω → ℕ) (P inside : Finset ℕ) (L : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hn : ∀ ω ∈ S.s, f ω ≠ 0)
    (hcap : ∀ ω ∈ S.s, ∀ p ∈ P, (f ω).factorization p ≤ L) :
    S.expectation (fun ω =>
      ((generalGCoefficientRecord P inside (f ω).factorization).coloredExcess.codeLength : ℝ)) =
      ∑ p ∈ P, ∑ r ∈ Icc 2 L, S.arithmeticDivisibilityMass f (p^r) := by
  rw [S.actualGeneralGCodeLength_expectation]
  exact S.actualExcessExpectation_eq_divisibility_sum f P L hprime hn hcap

/-- The outside mean is likewise a sum of original divisibility events,
without conditioning on a selected prime or a remainder record. -/
theorem actualGeneralGOutsideCount_expectation_eq_divisibility_sum
    (f : Ω → ℕ) (P inside : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hn : ∀ ω ∈ S.s, f ω ≠ 0) :
    S.expectation (fun ω =>
      ((generalGCoefficientRecord P inside (f ω).factorization).outsideCount : ℝ)) =
      ∑ p ∈ P.filter (fun p => p ∉ inside), S.arithmeticDivisibilityMass f p := by
  have hpoint : ∀ ω ∈ S.s,
      ((generalGCoefficientRecord P inside (f ω).factorization).outsideCount : ℝ) =
        ∑ p ∈ P.filter (fun p => p ∉ inside), (if p ∣ f ω then (1 : ℝ) else 0) := by
    intro ω hω
    rw [generalG_outsideCount_eq]
    have hset : P.filter (fun p => p ∉ inside ∧ 0 < (f ω).factorization p) =
        (P.filter fun p => p ∉ inside).filter (fun p => p ∣ f ω) := by
      ext p
      simp only [mem_filter]
      by_cases hp : p ∈ P
      · have hd := (hprime p hp).dvd_iff_one_le_factorization (hn ω hω)
        simp only [hp, true_and, hd, Nat.succ_le_iff]
      · simp only [hp, false_and]
    rw [hset, card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro p hp
    split_ifs <;> norm_num
  calc
    _ = S.expectation (fun ω => ∑ p ∈ P.filter (fun p => p ∉ inside),
        (if p ∣ f ω then (1 : ℝ) else 0)) := by
      unfold expectation
      apply sum_congr rfl
      intro ω hω
      dsimp only
      rw [hpoint ω hω]
    _ = _ := by
      rw [S.expectation_finset_sum_exact]
      exact sum_congr rfl fun p _ => (S.arithmeticDivisibilityMass_eq_indicator f p).symm

end Sample
end
end LambertDigits.Digits.Foundation.EntropyTransfer
