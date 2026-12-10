import LambertDigits.Pairs.FixedGap.Definitions
import LambertDigits.Pairs.FixedGap.SkellamLaw

/-! # Explicit proved contracts for the fixed-gap theorem

These are propositions, never axioms. `UniformProgressionLaw` is the
interface of Lemma, now proved from fully active AS in `ProgressionLaw`.
`MarkedDyadicAssembly` and `DyadicPrefixTransfer` are proved in their
corresponding modules. All four contracts have proof terms; no contract
remains as an argument of the final assembled single-gap theorem.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), the actual upper
endpoint T_u of the Poisson prime window. -/
def modelUpperEndpoint (u : ℝ) : ℝ := u ^ ((LambertDigits.Correlation.Interface.lam u ^ 4)⁻¹)

/-- Paper: app:proof-single-gap (Appendix C.2), the actual finite
prime window, with its strict lower and closed upper endpoint. -/
def modelPrimes (u : ℝ) : Finset ℕ :=
  (range (⌊modelUpperEndpoint u⌋₊ + 1)).filter
    (fun p => p.Prime ∧ primeCutoff u < p)

/-- Paper: app:proof-single-gap (Appendix C.2), the actual parameter
μ_u of each independent Poisson variable. -/
def modelMean (u : ℝ) : ℝ := ∑ p ∈ modelPrimes u, (1 : ℝ) / p

/-- Paper: app:proof-single-gap (Appendix C.2), the central mass of
the actual independent Poisson difference. -/
def centralMass (u : ℝ) : ℝ := skellamMass (modelMean u) 0

/-- Paper: lem:sg-progressions (Lemma C.2), the stated relative error rate. -/
def relativeErrorRate (u : ℝ) : ℝ :=
  (Real.log (LambertDigits.Correlation.Interface.lam u)) ^ 2 * LambertDigits.Correlation.Interface.lam u ^ (-(1 / 4 : ℝ))

/-- Paper: lem:sg-progressions (Lemma C.2), the analytical uniform
progression interface, proved in `ProgressionLaw`. The interval bounds
for D are proved separately. This definition itself is not a proof. -/
def UniformProgressionLaw : Prop :=
  ∀ {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ), 1 ≤ b → ∀ m : ℤ, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ u : ℝ in atTop, ∀ W : ℕ, 1 ≤ W → W ∣ modelPeriod u →
        (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ (25 : ℕ) → ∀ s : ℤ,
          |(W : ℝ) * progressionMass d b m s W u -
            centralMass u * classFactor d b m s W u| ≤
              C * centralMass u * relativeErrorRate u

/-- Paper: app:proof-single-gap (Appendix C.2), the fixed truncation
exception. Its parameters are fixed before the scale limit is taken. -/
def markMismatch (y k n : ℕ) : Prop :=
  (∃ p : ℕ, p.Prime ∧ p ≤ y ∧ p ^ (k + 1) ∣ n) ∨
    (∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 2 ∣ n)

/-- Paper: app:proof-single-gap (Appendix C.2), the exact error
ε(y,k), including the convergent tail over all larger primes. -/
def markCutoffError (y k : ℕ) : ℝ :=
  (∑ p ∈ (range (y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ (k + 1)) +
    ∑' p : ℕ, if p.Prime ∧ y < p then (1 : ℝ) / (p : ℝ) ^ 2 else 0

/-- Paper: eq:sg-mark-split (Equation C.16), the literal mismatch
count with the exact exponent equation retained. -/
def markMismatchMass {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (y k h : ℕ) (u : ℝ) : ℝ :=
  (((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (fun n =>
    markMismatch y k (n + h) ∧ exponentDifference d b n = m)).card : ℝ) / u

/-- Paper: app:proof-single-gap (Appendix C.2), relative mark
truncation, with the fixed cuts chosen before u tends to infinity.
It is proved from fully active AS in RelativeMismatch; no independence is used. -/
def RelativeMarkMismatch : Prop :=
  ∀ {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ), 1 ≤ b → ∀ (m : ℤ) (y k : ℕ),
      (∀ p ∈ d.S₀, p ≤ y) → 1 ≤ k → ∀ h : ℕ, (h = 0 ∨ h = b) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℝ in atTop,
          markMismatchMass d b m y k h u ≤ centralMass u * (markCutoffError y k + ε)

/-- Paper: app:proof-single-gap (Appendix C.2), the rescaled exact
dyadic count through all real scales. -/
def normalizedDyadicCount {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (u : ℝ) : ℝ :=
  (2 * Real.sqrt (Real.pi * LambertDigits.Correlation.Interface.lam u) / u) *
    (((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (exactEvent d b m S)).card : ℝ)

/-- Paper: app:proof-single-gap (Appendix C.2), the complete
one-scale assembly from the two analytic contracts. This proposition
is proved in MarkedDyadic; the literal natural phase density and the
ordered removal of fixed mark cuts are part of that proof. -/
def MarkedDyadicAssembly : Prop :=
  UniformProgressionLaw → RelativeMarkMismatch →
    ∀ {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
      (b : ℕ), 1 ≤ b → ∀ (m : ℤ) (S : Set (ℤ × ℤ)),
        ∃ κ : ℝ, HasPhaseDensity d b m S κ ∧
          Tendsto (normalizedDyadicCount d b m S) atTop (𝓝 κ)

/-- Paper: app:proof-single-gap (Appendix C.2), the general
slowly varying dyadic-to-prefix transfer, with real endpoints throughout.
The arbitrary predicate is the actual event being counted.
This proposition is proved in DyadicPrefix. -/
def DyadicPrefixTransfer : Prop :=
  ∀ (P : ℕ → Prop) (κ : ℝ),
    Tendsto (fun u : ℝ =>
      (2 * Real.sqrt (Real.pi * LambertDigits.Correlation.Interface.lam u) / u) *
        (((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter P).card : ℝ)) atTop (𝓝 κ) →
    Tendsto (fun x : ℝ =>
      (2 * Real.sqrt (Real.pi * LambertDigits.Correlation.Interface.lam x) / x) *
        (((Ioc 0 ⌊x⌋₊).filter P).card : ℝ)) atTop (𝓝 κ)

end LambertDigits.Pairs.FixedGap
