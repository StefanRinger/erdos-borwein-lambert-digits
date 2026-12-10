import LambertDigits.Pisot.Transfer.ActiveRemainder

/-! A first two-prime moment input on the literal real arithmetic source.
This file does not assert the complete real-scale conclusion of Lemma.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual two-distinct-prime
CRT count on a real source, with one common arbitrary signed offset. -/
theorem realSignedPrimePairCountError {N : ℝ} (hN : 0 ≤ N)
    {Q p q : ℕ} (hQ : 0 < Q) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpQ : p.Coprime Q) (hqQ : q.Coprime Q)
    (s : Fin Q) (t : ℤ) :
    |(((probe N Q s).filter fun n : ℕ =>
        (p : ℤ) ∣ (n : ℤ) + t ∧ (q : ℤ) ∣ (n : ℤ) + t).card : ℝ) -
      (N / Q) / ((p * q : ℕ) : ℝ)| ≤ 1 := by
  let P : Finset ℕ := {p, q}
  let u := LambertDigits.Sieve.natShift {t} P t
  have hP : ∀ r ∈ P, r.Prime := by
    intro r hr
    rcases (by simpa only [P, mem_insert, mem_singleton] using hr : r = p ∨ r = q) with rfl | rfl
    · exact hp
    · exact hq
  have hPQ : ∀ r ∈ P, r.Coprime Q := by
    intro r hr
    rcases (by simpa only [P, mem_insert, mem_singleton] using hr : r = p ∨ r = q) with rfl | rfl
    · exact hpQ
    · exact hqQ
  have hdiam : ∀ r ∈ P, ∀ v ∈ ({u} : Finset ℕ),
      ∀ w ∈ ({u} : Finset ℕ), |(v : ℝ) - w| < (r : ℝ) := by
    intro r hr v hv w hw
    rw [mem_singleton.mp hv, mem_singleton.mp hw, sub_self, abs_zero]
    exact_mod_cast (hP r hr).pos
  have heP (n : ℕ) : p ∣ n + u ↔ (p : ℤ) ∣ (n : ℤ) + t :=
    LambertDigits.Sieve.nat_shift_divisible_iff {t} P hP n (mem_singleton_self t) (by simp [P])
  have heQ (n : ℕ) : q ∣ n + u ↔ (q : ℤ) ∣ (n : ℤ) + t :=
    LambertDigits.Sieve.nat_shift_divisible_iff {t} P hP n (mem_singleton_self t) (by simp [P])
  have hh := LambertDigits.Sieve.hits_sample_card_error N hN Q hQ {u} P hP hPQ hdiam s
  simpa [LambertDigits.Sieve.hitsSample, LambertDigits.Sieve.primeHits, P, hpq, heP, heQ,
    div_eq_mul_inv, mul_assoc] using hh

/-- Paper: lem:rest, lem:var (Lemma F.2), the normalized actual pair
probability on the real source, retaining its exact cardinality. -/
theorem realSignedPrimePairProbabilityError {N : ℝ} {Q p q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpQ : p.Coprime Q) (hqQ : q.Coprime Q)
    (s : Fin Q) (t : ℤ) :
    |(((probe N Q s).filter fun n : ℕ =>
        (p : ℤ) ∣ (n : ℤ) + t ∧ (q : ℤ) ∣ (n : ℤ) + t).card : ℝ) /
      (probe N Q s).card - 1 / ((p * q : ℕ) : ℝ)| ≤ 4 * Q / N := by
  have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ)).trans hN
  apply progression_normalization_nat N Q (p * q) _ _ hQ hN
    (Nat.mul_pos hp.pos hq.pos)
  · simpa only [div_div] using
      realSignedPrimePairCountError hN0 hQ hp hq hpq hpQ hqQ s t
  · exact (sample_card_error_sharp N Q s hN0 hQ).le

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realSignedPrimePairCountError

#print axioms LambertDigits.Foundations.Analytic.realSignedPrimePairProbabilityError
