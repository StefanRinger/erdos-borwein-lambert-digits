import LambertDigits.Resonance.Natural.PureData
import LambertDigits.Correlation.Interface.Basic

/-!
# Literal counts and periods for the fixed-gap theorem

The exponent difference is taken in the integers. In particular negative
target differences are retained. The local period Q and the progression
modulus W remain separate definitions.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: cor:single-gap (Corollary 4.7), the actual pure exponent E. -/
def exponent {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (n : ℕ) : ℕ :=
  d.toPureLocalData.exponent n

/-- Paper: cor:single-gap (Corollary 4.7), the actual signed integer mark U. -/
def unitMark {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (n : ℕ) : ℤ :=
  d.toPureLocalData.unitMark n

/-- Paper: eq:single-gap (Equation 4.6), an exact integer difference. -/
def exponentDifference {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b n : ℕ) : ℤ := (exponent d (n + b) : ℤ) - exponent d n

/-- Paper: cor:single-gap (Corollary 4.7), both actual marks in their
source order. -/
def markPair {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b n : ℕ) : ℤ × ℤ := (unitMark d n, unitMark d (n + b))

/-- Paper: eq:single-gap (Equation 4.6), the exact event being counted. -/
def exactEvent {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (n : ℕ) : Prop :=
  markPair d b n ∈ S ∧ exponentDifference d b n = m

/-- Paper: cor:single-gap (Corollary 4.7), the local-data event whose
natural density is the leading constant κ. -/
def phaseEvent {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (n : ℕ) : Prop :=
  markPair d b n ∈ S ∧ (t : ℤ) ∣ exponentDifference d b n - m

/-- Paper: eq:single-gap (Equation 4.6), the prefix count at a real scale. -/
def exactPrefixCount {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (x : ℝ) : ℕ :=
  ((Ioc 0 ⌊x⌋₊).filter (exactEvent d b m S)).card

/-- Paper: cor:single-gap (Corollary 4.7), the natural local-data frequency. -/
def phaseFrequency {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (x : ℝ) : ℝ :=
  (((Ioc 0 ⌊x⌋₊).filter (phaseEvent d b m S)).card : ℝ) / x

/-- Paper: cor:single-gap (Corollary 4.7), the density assertion alone. -/
def HasPhaseDensity {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (κ : ℝ) : Prop :=
  Tendsto (phaseFrequency d b m S) atTop (𝓝 κ)

/-- Paper: eq:single-gap (Equation 4.6), the actual rescaled prefix count. -/
def normalizedPrefixCount {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (x : ℝ) : ℝ :=
  (2 * Real.sqrt (Real.pi * LambertDigits.Correlation.Interface.lam x) / x) * exactPrefixCount d b m S x

/-- Paper: lem:sg-progressions (Lemma C.2), the literal dyadic progression count. -/
def progressionCount {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m s : ℤ) (W : ℕ) (u : ℝ) : ℕ :=
  ((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (fun n : ℕ =>
    (n : ℤ) % (W : ℤ) = s % (W : ℤ) ∧ exponentDifference d b n = m)).card

/-- Paper: lem:sg-progressions (Lemma C.2), N(u;s,W), normalized by u. -/
def progressionMass {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m s : ℤ) (W : ℕ) (u : ℝ) : ℝ :=
  (progressionCount d b m s W u : ℝ) / u

/-- Paper: app:proof-single-gap (Appendix C.2), P = ceil(λ¹²). -/
def primeCutoff (u : ℝ) : ℕ := ⌈LambertDigits.Correlation.Interface.lam u ^ (12 : ℕ)⌉₊

/-- Paper: app:proof-single-gap (Appendix C.2), the primes at most P. -/
def smallPrimes (u : ℝ) : Finset ℕ :=
  (range (primeCutoff u + 1)).filter Nat.Prime

/-- Paper: app:proof-single-gap (Appendix C.2), the individual cap k_p. -/
def valuationCap (u : ℝ) (p : ℕ) : ℕ :=
  ⌈30 * Real.log (LambertDigits.Correlation.Interface.lam u) / Real.log p⌉₊

/-- Paper: lem:sg-progressions (Lemma C.2), the full local model period Q. -/
def modelPeriod (u : ℝ) : ℕ :=
  ∏ p ∈ smallPrimes u, p ^ valuationCap u p

/-- Paper: app:proof-single-gap (Appendix C.2), w = ceil((log λ)²). -/
def tailBudget (u : ℝ) : ℕ := ⌈Real.log (LambertDigits.Correlation.Interface.lam u) ^ (2 : ℕ)⌉₊

/-- Paper: app:proof-single-gap (Appendix C.2), the capped p-adic valuation.
The zero residue has capped valuation k_p; `Nat.factorization 0 = 0`
must not be used as its periodic representative. -/
def cappedValuation (u : ℝ) (p n : ℕ) : ℕ :=
  if n = 0 then valuationCap u p else min (n.factorization p) (valuationCap u p)

/-- Paper: app:proof-single-gap (Appendix C.2), the total capped valuation. -/
def cappedValuationTotal (u : ℝ) (n : ℕ) : ℕ :=
  ∑ p ∈ smallPrimes u, cappedValuation u p n

/-- Paper: lem:sg-progressions (Lemma C.2), the actual recorded exponent
κ_Q; exceptional factors at valuation zero remain in the prime sum. -/
def recordedExponent {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (u : ℝ) (n : ℕ) : ℕ :=
  if cappedValuationTotal u n ≤ tailBudget u then
    ∑ p ∈ smallPrimes u, d.e p (cappedValuation u p n)
  else 0

/-- Paper: lem:sg-progressions (Lemma C.2), the exact class factor D(s,W).
The interval bound 0 ≤ D ≤ 1 is to be proved under W | Q and W > 0. -/
def classFactor {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m s : ℤ) (W : ℕ) (u : ℝ) : ℝ :=
  ((W : ℝ) / modelPeriod u) *
    (((range (modelPeriod u)).filter (fun n : ℕ =>
      (n : ℤ) % (W : ℤ) = s % (W : ℤ) ∧
      (t : ℤ) ∣ (recordedExponent d u (n + b) : ℤ) -
        recordedExponent d u n - m)).card : ℝ)

/-- Paper: eq:single-gap (Equation 4.6), exact equality implies the
local congruence, without replacing the equality by that congruence. -/
theorem exactEvent_implies_phaseEvent {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m : ℤ)
    (S : Set (ℤ × ℤ)) (n : ℕ) : exactEvent d b m S n → phaseEvent d b m S n := by
  rintro ⟨hmark, hdiff⟩
  refine ⟨hmark, ?_⟩
  rw [hdiff, sub_self]
  exact dvd_zero _

/-- Paper: lem:sg-progressions (Lemma C.2), the local period is positive. -/
theorem modelPeriod_pos (u : ℝ) : 0 < modelPeriod u := by
  unfold modelPeriod
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Finset.mem_filter.mp hp).2.pos _

/-- Paper: lem:sg-progressions (Lemma C.2), positivity of the actual class factor. -/
theorem classFactor_nonneg {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m s : ℤ) (W : ℕ) (u : ℝ) : 0 ≤ classFactor d b m s W u := by
  unfold classFactor
  positivity

end LambertDigits.Pairs.FixedGap
