import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteArithmeticEntropyTransfer
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SignedAPSeriesNormality
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupplementEndpoints

/-! # Concrete inputs for the optional independent-base direction

The raw source is the full product-Poisson law on all read offsets. Counts
are actual prime divisibility counts; the code is the ordinary top word
of the actual exponential truncation. The finite coarse record consists
of the retained pivot counts, not the unbounded raw multiset record.

This file defines the data and the separate arithmetic, atom and coverage
contracts. Their common actual instance is constructed in `LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PaperData` and
`LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PaperSelection`, with the remaining estimates proved in `LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomsClosure` and
`LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ScoreClosure`. No entropy or normality conclusion is put into the data.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer

structure ExponentialData {a : ℕ} (d : MStarData a) where
  D : ℕ → ℕ
  L : ℕ → ℕ
  J : ℕ → ℕ
  Q : ℕ → ℕ
  w : ℕ → ℕ
  z : ℕ → ℝ
  remainderSize : ℕ → ℕ → ℕ
  remainder : ∀ Y s, ℕ → Fin (remainderSize Y s)
  coefficient : ∀ Y s, Fin (remainderSize Y s) →
    ↥(Ioc (D Y / 2) (D Y)) → ↥(Ioc 0 (J Y)) → ℝ
  site : ∀ Y s, ↥(Ioc (D Y / 2) (D Y)) → ↥(Ioc 0 (J Y)) →
    Fin (D Y * (J Y + 1) + 1)
  site_eq : ∀ Y s r j,
    (site Y s r j : ℕ) = (r : ℕ) * (j : ℕ) +
      (ceilIndex (r : ℕ) s * (r : ℕ) - s)
  pivotCounts : ∀ Y s, Fin (remainderSize Y s) →
    (Fin (D Y * (J Y + 1) + 1) → ℕ) →
    ↥(Ioc (D Y / 2) (D Y)) → Fin (J Y + 1)
  theta : ℕ → ℝ
  tailEvent : ℕ → ℕ → ℕ → Prop

namespace ExponentialData
variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

def scale (Y : ℕ) : ℕ := C.D Y * Y
abbrev ReadOffset (Y : ℕ) := Fin (C.D Y * (C.J Y + 1) + 1)
abbrev Source (Y : ℕ) := C.ReadOffset Y → ℕ
abbrev Dilation (Y : ℕ) := ↥(Ioc (C.D Y / 2) (C.D Y))
abbrev Remainder (Y s : ℕ) := Fin (C.remainderSize Y s)
abbrev PivotRecord (Y : ℕ) := C.Dilation Y → Fin (C.J Y + 1)

def primes (Y : ℕ) : Finset ℕ := activePrimeWindow d.P₀ (C.w Y) (C.z Y)
def mean (Y : ℕ) : ℝ := ∑ p ∈ C.primes Y, (p : ℝ)⁻¹
def counts (Y n : ℕ) : C.Source Y :=
  fun t => ((C.primes Y).filter (fun p => p ∣ n + (t : ℕ))).card
def reference (Y : ℕ) : C.Source Y → ℝ :=
  poissonProductWeight (fun _ : C.ReadOffset Y => C.mean Y)

theorem mean_nonneg (Y : ℕ) : 0 ≤ C.mean Y := by
  exact sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

theorem reference_nonneg (Y : ℕ) (x : C.Source Y) : 0 ≤ C.reference Y x :=
  poissonProductWeight_nonneg (fun _ => C.mean_nonneg Y) x

theorem reference_hasSum (Y : ℕ) : HasSum (C.reference Y) 1 :=
  hasSum_poissonProductWeight (fun _ => C.mean_nonneg Y)

def truncation (B Y s : ℕ) (w : C.Remainder Y s) (x : C.Source Y)
    (r : C.Dilation Y) : ℝ :=
  ∑ j : ↥(Ioc 0 (C.J Y)),
    ((a : ℝ) ^ x (C.site Y s r j) * C.coefficient Y s w r j) /
      (B : ℝ) ^ (j : ℕ)

def code {B : ℕ} (hB : 0 < B) (Y s : ℕ)
    (w : C.Remainder Y s) (x : C.Source Y) : JointWordAlphabet B (C.L Y) (C.D Y) :=
  fun r => wordCodeFin hB (C.L Y) (C.truncation B Y s w x r)

def score (Y : ℕ) (e : C.PivotRecord Y) : ℝ :=
  (∑ r : C.Dilation Y, ((e r : ℕ) : ℝ)) * Real.log (1 / C.theta Y)

/-- The exact finite AP weight, extended by zero, defined even at small scales. -/
def sourceWeight (Y s n : ℕ) : ℝ :=
  if n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s then
    1 / ((LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s).card : ℝ)
  else 0

/-- Explicit maximal coupling retaining n, and therefore its actual remainder. -/
def coupling (Y s : ℕ) : ℕ × C.Source Y → ℝ :=
  arithmeticCoupling (C.sourceWeight Y s) (C.counts Y) (C.reference Y)

def expectedScore (Y s : ℕ) : ℝ :=
  ∑' z : ℕ × C.Source Y, C.coupling Y s z *
    C.score Y (C.pivotCounts Y s (C.remainder Y s z.1) z.2)

def capacity (B Y : ℕ) : ℝ :=
  ((Ioc (C.D Y / 2) (C.D Y)).card : ℝ) * (C.L Y : ℝ) * Real.log B

def meanScore (Y : ℕ) : ℝ := (∑ s ∈ range (C.Q Y), C.expectedScore Y s) / C.Q Y
def meanTV (Y : ℕ) : ℝ :=
  (∑ s ∈ range (C.Q Y),
    countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s) (C.reference Y)) / C.Q Y
def remainderCost (B Y : ℕ) : ℝ :=
  ((∑ s ∈ range (C.Q Y),
    apEntropy (C.remainder Y s) (C.scale Y) (C.Q Y) s) / C.Q Y) / C.capacity B Y
def coverageDeficit (B Y : ℕ) : ℝ := max 0 (1 - C.meanScore Y / C.capacity B Y)

/-- Exact sitewise identity at the actual coefficient, before any code is taken. -/
def coefficientsIdentity : Prop :=
  ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
    ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
    ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
      (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
        (a : ℝ) ^ (C.counts Y n (C.site Y s r j)) *
          C.coefficient Y s (C.remainder Y s n) r j

def modelApproximation : Prop := Tendsto C.meanTV atTop (𝓝 0)
def remainderEntropy (B : ℕ) : Prop := Tendsto (C.remainderCost B) atTop (𝓝 0)

/-- The marginalised version of X:atom on the same full reference law,
proved for the actual selected data in the atom-closure module. -/
def localAtoms {B : ℕ} (hB : 0 < B) : Prop :=
  ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
    ∀ w : C.Remainder Y s, ∀ c : JointWordAlphabet B (C.L Y) (C.D Y),
    ∀ e : C.PivotRecord Y,
      weightedEventMass (C.reference Y)
          {x | C.code hB Y s w x = c ∧ C.pivotCounts Y s w x = e} ≤
        weightedEventMass (C.reference Y) {x | C.pivotCounts Y s w x = e} *
          Real.exp (-C.score Y e)

/-- Positive part of the actual averaged information shortfall.
The reference vector and W are evaluated under the explicit coupling. -/
def chartsCoverage (B : ℕ) : Prop := Tendsto (C.coverageDeficit B) atTop (𝓝 0)

structure FrameworkConditions (B : ℕ) : Prop where
  D_pos : ∀ᶠ Y in atTop, 1 ≤ C.D Y
  Q_pos : ∀ᶠ Y in atTop, 0 < C.Q Y
  dilation_dvd_modulus : ∀ᶠ Y in atTop, ∀ r : C.Dilation Y, (r : ℕ) ∣ C.Q Y
  small_dilations : ∀ᶠ Y in atTop, C.D Y ≤ C.w Y
  theta_range : ∀ᶠ Y in atTop, 0 < C.theta Y ∧ C.theta Y < 1
  L_large : Tendsto C.L atTop atTop
  short_words : Tendsto (fun Y => (C.L Y : ℝ) / Y) atTop (𝓝 0)
  small_modulus : Tendsto (fun Y => (C.Q Y : ℝ) / (C.scale Y : ℝ)) atTop (𝓝 0)
  tail_small : ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
    ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
      ¬C.tailEvent Y s n → ∀ r : C.Dilation Y,
        |signedSeriesFarTail d.coeff B (ceilIndex (r : ℕ) n) (C.J Y)| <
          1 / (B : ℝ) ^ C.L Y
  tail_rare : Tendsto
    (fun Y => averageAPBadProbability (C.tailEvent Y) (C.scale Y) (C.Q Y)) atTop (𝓝 0)

end ExponentialData
end LambertDigits.Resonance.Geometry.Converse
