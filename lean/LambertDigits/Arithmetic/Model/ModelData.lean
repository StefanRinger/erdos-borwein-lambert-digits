import LambertDigits.Arithmetic.Model.Parameter
import LambertDigits.Arithmetic.Model.KernelData
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # Countable models before finite target list projection

Real probability masses with `HasSum... 1` are used. KL sums are
explicitly to be read as finite relative entropy only under their
summability condition. The core contracts are centralized in the
assumptions module, not in this data module.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Arithmetic.Model

structure DiscreteDistribution (A : Type) where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  sum : HasSum mass 1

def discreteEntropy {A : Type} (p : DiscreteDistribution A) : ℝ :=
  ∑' a, -p.mass a * Real.log (p.mass a)

def klSummand {A : Type} (p q : A → ℝ) (a : A) : ℝ := by
  classical
  exact if p a = 0 then 0 else p a * Real.log (p a / q a)

def discreteKL {A : Type} (p q : A → ℝ) : ℝ := ∑' a, klSummand p q a

def productMass {k : ℕ} (q : Fin k → DiscreteDistribution ℕ) (x : Fin k → ℕ) : ℝ :=
  ∏ i, (q i).mass (x i)

/-- S-B in the countable form needed here: Z,W,X are natural site values,
and the entire coupling may be arbitrary. Only the Z vector is independent.
The remainder field W is not incorrectly made independent. -/
structure BudgetData (k : ℕ) where
  shared : DiscreteDistribution ((Fin k → ℕ) × (Fin k → ℕ))
  Z : Fin k → DiscreteDistribution ℕ
  W : Fin k → DiscreteDistribution ℕ
  X : DiscreteDistribution (Fin k → ℕ)
  q : Fin k → DiscreteDistribution ℕ
  f : Fin k → ℕ → ℕ → ℕ
  injective : ∀ i w, Function.Injective (fun z => f i z w)
  zIndependent : ∀ z, (∑' w, shared.mass (z, w)) = ∏ i, (Z i).mass (z i)
  W_marginal : ∀ i w, (∑' zw, if zw.2 i = w then shared.mass zw else 0) = (W i).mass w
  xImage : ∀ x, (∑' zw, if (∀ i, f i (zw.1 i) (zw.2 i) = x i)
    then shared.mass zw else 0) = X.mass x
  qImage : ∀ i x, (∑' zw : ℕ × ℕ, if f i zw.1 zw.2 = x
    then (Z i).mass zw.1 * (W i).mass zw.2 else 0) = (q i).mass x
  wEntropyFinite : ∀ i, Summable (fun w => -(W i).mass w * Real.log ((W i).mass w))

/-- The finite laws are exactly the pushforwards of the countable laws.
The initial information s is retained in every quantity. -/
def isListProjection {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k)
    (P : S → DiscreteDistribution (Fin k → ℕ))
    (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J)) : Prop :=
  (∀ s x, F.P s x = ∑' y, if (∀ i, A s i (y i) = x i) then (P s).mass y else 0) ∧
  (∀ s i z, F.q s i z = ∑' y, if A s i y = z then (q s i).mass y else 0)

namespace PaperParameter

/-- The upper endpoint of the middle window; the power is exp(log N / λ⁴). -/
def windowUpper (Y : ℝ) : ℝ := Real.exp (Real.log (N Y) / lambda Y ^ 4)

def meanPrimes (Y : ℝ) : Finset ℕ :=
  (⌊windowUpper Y⌋₊).primesLE.filter fun p => P Y < p

def poissonMean (Y : ℝ) : ℝ := ∑ p ∈ meanPrimes Y, (p : ℝ)⁻¹

def meanCount (Y : ℝ) (n t : ℕ) : ℕ :=
  ((meanPrimes Y).filter fun p => p ∣ n + t).card

/-- The remainder counts only primes above the middle window. -/
def remainderCount (Y : ℝ) (n t : ℕ) : ℕ :=
  min (w Y) (((n + t).primeFactors.filter fun p : ℕ => windowUpper Y < (p : ℝ)).card)

def poissonMass (mu : ℝ) (j : ℕ) : ℝ := Real.exp (-mu) * mu ^ j / (j.factorial : ℝ)

abbrev Offset (Y : ℝ) := ↥(candidates Y)

/-- The full model coupling of Lemma, specialized to the parameters
actually used. It couples n with the entire independent Poisson field;
no independence between this field and `remainderCount` is asserted.
-/
structure ModelCoupling (Y : ℝ) (s : Fin (Q Y)) where
  law : DiscreteDistribution (ℕ × (Offset Y → ℕ))
  arith_marginal : ∀ n, (∑' z, law.mass (n, z)) = sampleWeight Y s n
  poisson_marginal : ∀ z, (∑' n, law.mass (n, z)) =
    ∏ t : Offset Y, poissonMass (poissonMean Y) (z t)
  error : (∑' nz, if (∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t)
    then law.mass nz else 0) ≤ 4 / lambda Y ^ 4

end PaperParameter

/-- The least common period of all divisibility conditions d≤D. -/
def divisorModulus (D : ℕ) : ℕ := (Icc 1 D).lcm id

theorem divisor_modulus_pos (D : ℕ) : 0 < divisorModulus D := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro d hd
  exact Nat.ne_of_gt (mem_Icc.mp hd).1

theorem dvd_divisor_modulus {D d : ℕ} (hd : d ∈ Icc 1 D) : d ∣ divisorModulus D :=
  Finset.dvd_lcm hd

theorem divisor_modulus_dvd {D Q : ℕ} (hQ : ∀ d ∈ Icc 1 D, d ∣ Q) :
    divisorModulus D ∣ Q := Finset.lcm_dvd_iff.mpr hQ

/-- A periodic exactly finite expression for divisor density.
The lcm is a common period of all divisibility conditions d≤D. -/
def divisorDensity (D : ℕ) : ℝ :=
  (((range (divisorModulus D)).filter fun s =>
    ∃ d ∈ Ioc (D / 2) D, d ∣ s).card : ℝ) / divisorModulus D

/-- Ω restricted to an arbitrary set of primes. -/
def OmegaIn (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ∑ p ∈ n.primeFactors.filter (fun p => p ∈ A), n.factorization p

end LambertDigits.Arithmetic.Model
