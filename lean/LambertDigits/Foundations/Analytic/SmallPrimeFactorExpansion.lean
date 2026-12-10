import LambertDigits.Foundations.Analytic.PaperSmallPrimeRecord
import LambertDigits.NumberFields.Galois.TruncatedPeriods
import LambertDigits.Arithmetic.Model.ModulusBounds

/-! finite original exponent and mark expansions, and the actual small gcd.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Analytic
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-capped-decomposition (Equation C.10), the original exponent
is exactly its finite small-prime sum when all original prime factors are included. -/
theorem exponentSmallPrimeExpansion {P N : ℕ}
    (hS : d.factors.S₀ ⊆ P.primesLE) (hN : N.primeFactors ⊆ P.primesLE) :
    d.exponent N = ∑ p ∈ P.primesLE, d.e p (N.factorization p) :=
  d.exponent_eq_sum_superset P.primesLE
    (fun _ hp => Nat.prime_of_mem_primesLE hp) hS N hN

/-- Paper: eq:res-capped-decomposition (Equation C.10), the original mark
is exactly its finite small-prime product, including exceptional valuation-zero factors. -/
theorem unitMarkSmallPrimeExpansion {P N : ℕ}
    (hS : d.factors.S₀ ⊆ P.primesLE) (hN : N.primeFactors ⊆ P.primesLE) :
    d.unitMark N = ∏ p ∈ P.primesLE, d.u p (N.factorization p) := by
  rw [d.unitMark_eq_prod_union]
  apply prod_subset (union_subset hS hN)
  intro p hp hnot
  have hpS : p ∉ d.factors.S₀ := fun h => hnot (mem_union_left _ h)
  have hpN : p ∉ N.primeFactors := fun h => hnot (mem_union_right _ h)
  have hz : N.factorization p = 0 := Finsupp.notMem_support_iff.mp
    (by simpa only [Nat.support_factorization] using hpN)
  rw [hz]
  exact (d.ordinary_zero p (Nat.prime_of_mem_primesLE hp) hpS).2

/-- Paper: eq:res-capped-decomposition (Equation C.10), the full original
record equals the small-prime record on a number supported on the small primes. -/
theorem rawSmallRecordEqFullOfPrimeFactors {P N : ℕ}
    (hS : d.factors.S₀ ⊆ P.primesLE) (hN : N.primeFactors ⊆ P.primesLE) :
    rawSmallRecord d P N = (d.exponent N, d.unitMark N) := by
  rw [exponentSmallPrimeExpansion d hS hN, unitMarkSmallPrimeExpansion d hS hN]
  rfl

/-- Paper: eq:res-capped-decomposition (Equation C.10), the actual small
record is the full original record of gcd(Q,m), once Q contains all its small valuations. -/
theorem rawSmallRecordEqGcd {P Q m : ℕ}
    (hS : d.factors.S₀ ⊆ P.primesLE) (hQ : Q ≠ 0) (hm : m ≠ 0)
    (hQprime : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hcap : ∀ p ∈ P.primesLE, m.factorization p ≤ Q.factorization p) :
    rawSmallRecord d P m = (d.exponent (Nat.gcd Q m), d.unitMark (Nat.gcd Q m)) := by
  have hG : (Nat.gcd Q m).primeFactors ⊆ P.primesLE := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨hQprime p hprime
      ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left Q m)), hprime⟩
  have hval (p : ℕ) (hp : p ∈ P.primesLE) :
      (Nat.gcd Q m).factorization p = m.factorization p := by
    rw [Nat.factorization_gcd hQ hm]
    change min (Q.factorization p) (m.factorization p) = m.factorization p
    exact min_eq_right (hcap p hp)
  rw [exponentSmallPrimeExpansion d hS hG, unitMarkSmallPrimeExpansion d hS hG]
  unfold rawSmallRecord
  apply Prod.ext <;> dsimp only
  · apply sum_congr rfl
    intro p hp
    rw [hval p hp]
  · apply prod_congr rfl
    intro p hp
    rw [hval p hp]

/-- Paper: eq:res-capped-decomposition (Equation C.10), unsaturated
small prime powers give the exact actual gcd record for any containing modulus. -/
theorem rawSmallRecordEqGcdOfUnsaturated {P Q m : ℕ} {k : ℕ → ℕ}
    (hS : d.factors.S₀ ⊆ P.primesLE) (hQ : Q ≠ 0) (hm : m ≠ 0)
    (hQprime : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hpower : ∀ p ∈ P.primesLE, p ^ k p ∣ Q)
    (hunsat : ∀ p ∈ P.primesLE, ¬ p ^ k p ∣ m) :
    rawSmallRecord d P m = (d.exponent (Nat.gcd Q m), d.unitMark (Nat.gcd Q m)) := by
  apply rawSmallRecordEqGcd d hS hQ hm hQprime
  intro p hp
  have hprime := Nat.prime_of_mem_primesLE hp
  have hmval : m.factorization p < k p := by
    apply Nat.lt_of_not_ge
    intro hle
    exact hunsat p hp ((hprime.pow_dvd_iff_le_factorization hm).mpr hle)
  exact hmval.le.trans ((hprime.pow_dvd_iff_le_factorization hQ).mp (hpower p hp))

/-- Paper: eq:res-capped-decomposition (Equation C.10), the literal
paper modulus has no prime divisor outside its printed small-prime range. -/
theorem paperModulusPrimeDivisorBound (X : ℝ) {p : ℕ} (hp : p.Prime)
    (hdiv : p ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q X) : p ≤ LambertDigits.Arithmetic.Model.PaperParameter.P X := by
  change p ∣ ∏ q ∈ (LambertDigits.Arithmetic.Model.PaperParameter.P X).primesLE,
    q ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X q at hdiv
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  exact (Nat.le_of_dvd (Nat.prime_of_mem_primesLE hq).pos
    (hp.dvd_of_dvd_pow hpq)).trans (Nat.le_of_mem_primesLE hq)

/-- Paper: eq:res-capped-decomposition (Equation C.10), the actual
small-factor record of m is the full original record of gcd(Q(X),m)
for the literal paper modulus and its unsaturated prime powers. -/
theorem rawSmallRecordEqPaperGcd {X : ℝ} {m : ℕ}
    (hS : d.factors.S₀ ⊆ (LambertDigits.Arithmetic.Model.PaperParameter.P X).primesLE) (hm : m ≠ 0)
    (hunsat : ∀ p ∈ (LambertDigits.Arithmetic.Model.PaperParameter.P X).primesLE,
      ¬ p ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p ∣ m) :
    rawSmallRecord d (LambertDigits.Arithmetic.Model.PaperParameter.P X) m =
      (d.exponent (Nat.gcd (LambertDigits.Arithmetic.Model.PaperParameter.Q X) m),
       d.unitMark (Nat.gcd (LambertDigits.Arithmetic.Model.PaperParameter.Q X) m)) := by
  exact rawSmallRecordEqGcdOfUnsaturated d hS
    (LambertDigits.Arithmetic.Model.PaperParameter.Q_pos X).ne' hm
    (fun p hp hdiv => paperModulusPrimeDivisorBound X hp hdiv)
    (fun p hp => LambertDigits.Arithmetic.Model.PaperParameter.primePower_dvd_Q hp) hunsat

#print axioms exponentSmallPrimeExpansion
#print axioms unitMarkSmallPrimeExpansion
#print axioms rawSmallRecordEqFullOfPrimeFactors
#print axioms rawSmallRecordEqGcd
#print axioms rawSmallRecordEqGcdOfUnsaturated
#print axioms paperModulusPrimeDivisorBound
#print axioms rawSmallRecordEqPaperGcd

end LambertDigits.Foundations.Analytic
