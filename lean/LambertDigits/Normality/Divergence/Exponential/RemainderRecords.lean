import LambertDigits.Normality.Divergence.Exponential.Model

/-!
# Actual local remainder records for the divergence class

The coefficient data are MStarDataDiv, with no active-density input. All exceptional zero-valuation
factors remain in the explicit local evaluation.
-/

namespace LambertDigits.Normality.Divergence.Exponential

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks
open scoped Classical

variable {a : ℕ}

def paperLargePrimes (D n : ℕ) : Finset ℕ :=
  n.factorization.support.filter fun p => D < p

def paperRepeatedPrimes (D n : ℕ) : Finset ℕ :=
  (paperLargePrimes D n).filter fun p => 2 ≤ n.factorization p

def paperOutsideActivePrimes (d : MStarDataDiv a) (D : ℕ) (P : Finset ℕ)
    (n : ℕ) : Finset ℕ :=
  (paperLargePrimes D n).filter fun p => p ∈ d.P₀ ∧ p ∉ P

/-- Paper: F:structure, proof component.
The Q component has literally the paper type `(v, ε, G_p(v))`.
The small valuations are complete before Ecap compression.
-/
structure PaperRestRecord (D : ℕ) where
  outsideActiveCount : ℕ
  repeatedLarge : Multiset (ℕ × Bool × ℕ)
  smallValuations : Fin (D + 1) → ℕ
  deriving DecidableEq

def paperRestRecord (d : MStarDataDiv a) (D : ℕ) (P : Finset ℕ) (n : ℕ) :
    PaperRestRecord D where
  outsideActiveCount := (paperOutsideActivePrimes d D P n).card
  repeatedLarge := (paperRepeatedPrimes D n).val.map
    (fun p => (n.factorization p, decide (p ∈ d.P₀), d.G p (n.factorization p)))
  smallValuations := fun p => n.factorization (p : ℕ)

def PaperRestRecord.smallValuation {D : ℕ} (w : PaperRestRecord D) (p : ℕ) : ℕ :=
  if hp : p ≤ D then w.smallValuations ⟨p, Nat.lt_succ_of_le hp⟩ else 0

def paperRepeatedWeight (a : ℕ) (x : ℕ × Bool × ℕ) : ℝ :=
  (x.2.2 : ℝ) / (if x.2.1 then (a : ℝ) else 1)

/-- Paper: F:structure, proof component.
The small factor uses the actual difference between the valuations
at the common offset and those of the dilation.
-/
def PaperRestRecord.value {D : ℕ} (w : PaperRestRecord D)
    (d : MStarDataDiv a) (r : ℕ) : ℝ :=
  (a : ℝ) ^ w.outsideActiveCount *
    (∏ p ∈ D.primesLE, (d.localFactor p (w.smallValuation p - r.factorization p) : ℝ)) *
      (w.repeatedLarge.map (paperRepeatedWeight a)).prod

/-- Paper: F:structure, exact local remainder component.
-/
theorem paperLargePrimes_prime {D n p : ℕ} (hp : p ∈ paperLargePrimes D n) :
    p.Prime := by
  apply Nat.prime_of_mem_primeFactors
  simpa only [Nat.support_factorization] using (Finset.mem_filter.mp hp).1

/-- Paper: F:structure, exact local remainder component.
-/
theorem paperRestRecord_repeated_ge_two (d : MStarDataDiv a)
    (D : ℕ) (P : Finset ℕ) (n : ℕ) {x : ℕ × Bool × ℕ}
    (hx : x ∈ (paperRestRecord d D P n).repeatedLarge) : 2 ≤ x.1 := by
  dsimp only [paperRestRecord] at hx
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  exact (Finset.mem_filter.mp (show p ∈ paperRepeatedPrimes D n from hp)).2

/-- Paper: F:structure, exact local remainder component.
-/
theorem paperRestRecord_repeated_value_le (d : MStarDataDiv a)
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

/-- Paper: F:structure, exact local remainder component.
-/
theorem paperRestRecord_smallValuation (d : MStarDataDiv a)
    (D : ℕ) (P : Finset ℕ) (n p : ℕ) (hp : p ≤ D) :
    (paperRestRecord d D P n).smallValuation p = n.factorization p := by
  simp [PaperRestRecord.smallValuation, hp, paperRestRecord]

end

end LambertDigits.Normality.Divergence.Exponential
