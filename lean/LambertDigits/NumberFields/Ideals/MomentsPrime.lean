import LambertDigits.NumberFields.Ideals.MomentsGroup
import LambertDigits.NumberFields.Ideals.MomentsLimit
import LambertDigits.Applications.Classical.AbelMertens

/-! # Lagrange extraction for the literal prime Dirichlet sums

a bounded prime-value function gives actual prime
classes. Proved first `n+1` power-moment asymptotics imply the Abel and
Mertens laws of every class, with the exact finite distribution coefficient.
The universal Abel-to-Mertens comparison is reused without a new premise.
-/
noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Ideals

/-- The actual prime set on which the bounded count has value `f`. -/
def primeCountClass {n : ℕ} (value : Nat.Primes → CountValue n) (f : CountValue n) : Set ℕ :=
  {p | ∃ hp : p.Prime, value ⟨p, hp⟩ = f}

@[simp] theorem mem_primeCountClass {n : ℕ} (value : Nat.Primes → CountValue n)
    (f : CountValue n) (p : Nat.Primes) :
    (p : ℕ) ∈ primeCountClass value f ↔ value p = f := by
  constructor
  · rintro ⟨hp, he⟩
    exact he
  · intro he
    exact ⟨p.property, he⟩

/-- The actual `k`th weighted prime count moment. -/
def primeCountMoment {n : ℕ} (value : Nat.Primes → CountValue n) (s : ℝ) (k : ℕ) : ℝ :=
  ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s) * ((value p).val : ℝ) ^ k

/-- Genuine summability in the half-plane where the Euler products are compared. -/
theorem summable_prime_weight {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s)) :=
  ((Real.summable_nat_rpow).mpr (by linarith : -s < -1)).subtype (fun p => p.Prime)

/-- The finite class mass is exactly the original selected-prime Dirichlet sum. -/
theorem countMass_eq_primeDirichletSum {n : ℕ} (value : Nat.Primes → CountValue n)
    (s : ℝ) (f : CountValue n) :
    countMass (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s)) value f =
      selectedPrimeDirichletSum (primeCountClass value f) s := by
  unfold countMass selectedPrimeDirichletSum
  simp only [mem_primeCountClass]

/-- The polynomial moment of the actual finite prime distribution is
exactly the genuine weighted prime series. -/
theorem primeCountMoment_eq_finiteMoment {n : ℕ} (value : Nat.Primes → CountValue n)
    {s : ℝ} (hs : 1 < s) (k : ℕ) :
    primeCountMoment value s k =
      finiteMoment (fun f => selectedPrimeDirichletSum (primeCountClass value f) s) k := by
  calc
    _ = finiteMoment (countMass (fun p : Nat.Primes =>
        ((p : ℕ) : ℝ) ^ (-s)) value) k :=
      (countMass_moment (ι := Nat.Primes) (summable_prime_weight hs) value k).symm
    _ = _ := by
      congr 1
      funext f
      exact countMass_eq_primeDirichletSum value s f

/-- exact bounded-error extraction of every
actual prime class from the first `n+1` proved moment asymptotics.
-/
theorem primeCountClass_abelBound_of_moments {n : ℕ}
    (value : Nat.Primes → CountValue n) (law : CountValue n → ℝ)
    (hmoment : ∀ k : CountValue n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in 𝓝[>] 1,
        |primeCountMoment value s k.val -
          finiteMoment law k.val * Real.log (1 / (s - 1))| ≤ C) :
    ∀ f : CountValue n, PrimeAbelBound (primeCountClass value f) (law f) := by
  apply finiteMoment_bounded_error_extract
    (fun s f => selectedPrimeDirichletSum (primeCountClass value f) s)
    law (fun s => Real.log (1 / (s - 1)))
  intro k
  obtain ⟨C, hC, h⟩ := hmoment k
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with s hs hright
  rw [← primeCountMoment_eq_finiteMoment value hright k.val]
  exact hs

/-- the corresponding harmonic Mertens law,
using the already proved uniform prime Abel comparison.
-/
theorem primeCountClass_mertens_of_moments {n : ℕ}
    (value : Nat.Primes → CountValue n) (law : CountValue n → ℝ)
    (hmoment : ∀ k : CountValue n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in 𝓝[>] 1,
        |primeCountMoment value s k.val -
          finiteMoment law k.val * Real.log (1 / (s - 1))| ≤ C) :
    ∀ f : CountValue n, LambertDigits.Resonance.ZeroBlocks.ActiveMertens (primeCountClass value f) (law f) :=
  fun f => activeMertens_of_primeAbelBound _ _
    (primeCountClass_abelBound_of_moments value law hmoment f)

/-- the finite group tuple-orbit moment coefficients
extract precisely the Frobenius fixed-point distribution, including zero.
-/
theorem primeCountClass_mertens_of_orbit_moments
    (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (value : Nat.Primes → CountValue (Fintype.card X))
    (hmoment : ∀ k : CountValue (Fintype.card X), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in 𝓝[>] 1,
        |primeCountMoment value s k.val -
          (tupleOrbitCount G X k.val : ℝ) * Real.log (1 / (s - 1))| ≤ C) :
    ∀ f : CountValue (Fintype.card X),
      LambertDigits.Resonance.ZeroBlocks.ActiveMertens (primeCountClass value f) (fixedPointDistribution G X f) := by
  apply primeCountClass_mertens_of_moments value (fixedPointDistribution G X)
  simpa only [fixedPointDistribution_moment] using hmoment

#print axioms primeCountClass_abelBound_of_moments
#print axioms primeCountClass_mertens_of_moments
#print axioms primeCountClass_mertens_of_orbit_moments
end LambertDigits.NumberFields.Ideals
