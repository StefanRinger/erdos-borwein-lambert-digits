import LambertDigits.Normality.Divergence.Class
import LambertDigits.Profiles.Adaptive.LocalClass
import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Profiles on the resonant lattice -/

noncomputable section
open Filter
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.Normality.Divergence
open LambertDigits.Profiles.Adaptive
open LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.BinaryObstruction

/-- Number of distinct prime divisors in the indicated set. -/
def distinctCount (Q : Set ℕ) (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p => p ∈ Q).card

/-- Number of prime divisors in the indicated set, counted with multiplicity. -/
def totalCount (Q : Set ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.filter (fun p => p ∈ Q), n.factorization p

def IsCountOn (Q : Set ℕ) (f : ℕ → ℕ) : Prop :=
  f = distinctCount Q ∨ f = totalCount Q

/-- Multiset of positive valuations at primes in the specified set. -/
def exponents (Q : Set ℕ) (n : ℕ) : Multiset ℕ :=
  (n.primeFactors.filter fun p => p ∈ Q).val.map (fun p => n.factorization p)

def ExponentInvariant (Q : Set ℕ) (u : ℕ → ℤ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → exponents Q m = exponents Q n →
    exponents Qᶜ m = exponents Qᶜ n → u m = u n

def ExponentialGrowth (u : ℕ → ℤ) : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 2 ≤ K ∧
    ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * K ^ ArithmeticFunction.cardFactors n

def Extension (Q : Set ℕ) (v u : ℕ → ℤ) : Prop :=
  ExponentialGrowth u ∧ ExponentInvariant Q u ∧
    ∀ n : ℕ, 0 < n → Squarefree n → u n = v n

/-- Both lower bounds refer to the same total mass, including its constant two. -/
def SplitMass (P Q : Set ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop,
    activeMass P x ^ δ ≤ activePrimeReciprocalSum Q x ∧
    activeMass P x ^ δ ≤ activePrimeReciprocalSum (P \ Q) x

/-- The two coefficient families, with their distinguished prime sets. -/
def ProfileAndSplit (P : Set ℕ) (g : ℕ → ℤ) (δ : ℝ)
    (R : Set ℕ → (ℕ → ℤ) → Prop) : Prop :=
  (∀ {f : ℕ → ℕ}, IsCountOn P f →
     ∀ {ψ : ℕ → ℤ} {N : ℕ} {b Γ : ℝ} {s : ℕ → ℝ},
       ProfileClass ψ N b Γ s →
       (∀ᶠ v : ℕ in atTop, (v : ℝ) ^ (δ - 1 / 2) ≤ s v) →
       R P (fun n => ψ (f n) * g n)) ∧
  (∀ {Q : Set ℕ}, Q ⊆ P → SplitMass P Q δ →
     ∀ {f : ℕ → ℕ}, IsCountOn Q f →
       R Q (fun n => (f n : ℤ) * g n))

/-- The direct conclusions apply to arbitrary divergent active sets.
The uniform class uses its canonical representation with all primes active. -/
def ProfilesOnLattice : Prop :=
  ∀ {c r t : ℕ}, 2 ≤ c → 1 ≤ r → 1 ≤ t → ∀ {δ : ℝ}, 0 < δ →
    (∀ (d : MStarDataDiv (c ^ t)) {g : ℕ → ℤ},
      (∀ n : ℕ, 0 < n → g n = d.coeff n) →
      ProfileAndSplit d.P₀ g δ (fun _ v => IsNormal (c ^ r) (seriesValue (c ^ r) v))) ∧
    (∀ {g : ℕ → ℤ}, IsM (c ^ t) g →
      ProfileAndSplit {p : ℕ | p.Prime} g δ
        (fun Q v => ∀ u : ℕ → ℤ, Extension Q v u →
          IsNormal (c ^ r) (seriesValue (c ^ r) u)))

end LambertDigits.Resonance.Lattice
