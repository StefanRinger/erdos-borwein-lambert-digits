import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Coefficients

/-!
# The literal remainder from `F:structure`

`outsideActiveCount` counts every active large prime divisor outside
the window. `repeatedLarge` is exactly the multiset of triples
`(valuation, activity bit, G_p(valuation))` for all repeated large prime
divisors. It stores neither prime identities nor window membership.
The small valuations are initially stored in full; their subsequent
encoding through the residue class and `Ecap` is a separate step.
-/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks
open scoped Classical

variable {a : ℕ}

def paperLargePrimes (D n : ℕ) : Finset ℕ :=
  n.factorization.support.filter fun p => D < p

def paperRepeatedPrimes (D n : ℕ) : Finset ℕ :=
  (paperLargePrimes D n).filter fun p => 2 ≤ n.factorization p

def paperOutsideActivePrimes (d : MStarData a) (D : ℕ) (P : Finset ℕ)
    (n : ℕ) : Finset ℕ :=
  (paperLargePrimes D n).filter fun p => p ∈ d.P₀ ∧ p ∉ P

/-- The Q-component has literally the paper's type `(v, ε, G_p(v))`.
The small valuations are complete before Ecap compression. -/
structure PaperRestRecord (D : ℕ) where
  outsideActiveCount : ℕ
  repeatedLarge : Multiset (ℕ × Bool × ℕ)
  smallValuations : Fin (D + 1) → ℕ
  deriving DecidableEq

def paperRestRecord (d : MStarData a) (D : ℕ) (P : Finset ℕ) (n : ℕ) :
    PaperRestRecord D where
  outsideActiveCount := (paperOutsideActivePrimes d D P n).card
  repeatedLarge := (paperRepeatedPrimes D n).val.map
    (fun p => (n.factorization p, decide (p ∈ d.P₀), d.G p (n.factorization p)))
  smallValuations := fun p => n.factorization (p : ℕ)

def PaperRestRecord.smallValuation {D : ℕ} (w : PaperRestRecord D) (p : ℕ) : ℕ :=
  if hp : p ≤ D then w.smallValuations ⟨p, Nat.lt_succ_of_le hp⟩ else 0

def paperRepeatedWeight (a : ℕ) (x : ℕ × Bool × ℕ) : ℝ :=
  (x.2.2 : ℝ) / (if x.2.1 then (a : ℝ) else 1)

/-- The small factor uses the actual difference between the
valuations at the common offset and those of the dilation. -/
def PaperRestRecord.value {D : ℕ} (w : PaperRestRecord D)
    (d : MStarData a) (r : ℕ) : ℝ :=
  (a : ℝ) ^ w.outsideActiveCount *
    (∏ p ∈ D.primesLE, (d.localFactor p (w.smallValuation p - r.factorization p) : ℝ)) *
      (w.repeatedLarge.map (paperRepeatedWeight a)).prod

theorem paperLargePrimes_prime {D n p : ℕ} (hp : p ∈ paperLargePrimes D n) :
    p.Prime := by
  apply Nat.prime_of_mem_primeFactors
  simpa only [Nat.support_factorization] using (Finset.mem_filter.mp hp).1

theorem paperRestRecord_repeated_ge_two (d : MStarData a)
    (D : ℕ) (P : Finset ℕ) (n : ℕ) {x : ℕ × Bool × ℕ}
    (hx : x ∈ (paperRestRecord d D P n).repeatedLarge) : 2 ≤ x.1 := by
  dsimp only [paperRestRecord] at hx
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  exact (Finset.mem_filter.mp (show p ∈ paperRepeatedPrimes D n from hp)).2

theorem paperRestRecord_repeated_value_le (d : MStarData a)
    (D : ℕ) (P : Finset ℕ) (n : ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ D) {x : ℕ × Bool × ℕ}
    (hx : x ∈ (paperRestRecord d D P n).repeatedLarge) :
    (x.2.2 : ℝ) ≤ d.K ^ x.1 := by
  dsimp only [paperRestRecord] at hx
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  have hpL : p ∈ paperLargePrimes D n :=
    (Finset.mem_filter.mp (show p ∈ paperRepeatedPrimes D n from hp)).1
  have hpD : D < p := (Finset.mem_filter.mp hpL).2
  have hpS : p ∉ d.S₀ := by intro hpS; exact (not_le_of_gt hpD) (hS p hpS)
  exact d.G_growth p (paperLargePrimes_prime hpL) hpS _

theorem paperRestRecord_smallValuation (d : MStarData a)
    (D : ℕ) (P : Finset ℕ) (n p : ℕ) (hp : p ≤ D) :
    (paperRestRecord d D P n).smallValuation p = n.factorization p := by
  simp [PaperRestRecord.smallValuation, hp, paperRestRecord]

#print axioms paperRestRecord_repeated_ge_two
#print axioms paperRestRecord_repeated_value_le

end

end LambertDigits.Resonance.Geometry.Converse
