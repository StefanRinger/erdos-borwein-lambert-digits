import LambertDigits.MultiValue.Model.Class
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableArithmeticCoupling
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SignedAPSeriesNormality
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.KernelCollection

/-! # Concrete exponential model carrier for finitely many active values

The actual source retains every pair
of read offset and prime class. It is compared with the full product
of the corresponding Poisson laws. The arithmetic factorization,
model approximation, atom bound and coverage are separate propositions;
this carrier by itself does not establish the normality conclusion.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology

namespace LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer

/-- Shared geometric, arithmetic and finite-code carrier for the multivalue class.
-/
structure ModelData {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) where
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
    (Fin (D Y * (J Y + 1) + 1) × Fin rank → ℕ) →
    ↥(Ioc (D Y / 2) (D Y)) → Fin (J Y + 1)
  theta : ℕ → ℝ
  tailEvent : ℕ → ℕ → ℕ → Prop

namespace ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

def scale (Y : ℕ) : ℕ := C.D Y * Y
abbrev ReadOffset (Y : ℕ) := Fin (C.D Y * (C.J Y + 1) + 1)
abbrev Source (Y : ℕ) := C.ReadOffset Y × Fin rank → ℕ
abbrev Dilation (Y : ℕ) := ↥(Ioc (C.D Y / 2) (C.D Y))
abbrev Remainder (Y s : ℕ) := Fin (C.remainderSize Y s)
abbrev PivotRecord (Y : ℕ) := C.Dilation Y → Fin (C.J Y + 1)

def primes (Y : ℕ) (b : Fin rank) : Finset ℕ :=
  activePrimeWindow (d.P b) (C.w Y) (C.z Y)
def mean (Y : ℕ) (b : Fin rank) : ℝ := ∑ p ∈ C.primes Y b, (p : ℝ)⁻¹
def counts (Y n : ℕ) : C.Source Y :=
  fun tb => ((C.primes Y tb.2).filter (fun p => p ∣ n + (tb.1 : ℕ))).card
def reference (Y : ℕ) : C.Source Y → ℝ :=
  poissonProductWeight (fun tb : C.ReadOffset Y × Fin rank => C.mean Y tb.2)

/-- Nonnegative true active-window mean.
-/
theorem mean_nonneg (Y : ℕ) (b : Fin rank) : 0 ≤ C.mean Y b := by
  exact sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Nonnegative full product-Poisson weight.
-/
theorem reference_nonneg (Y : ℕ) (x : C.Source Y) : 0 ≤ C.reference Y x := by
  change 0 ≤ poissonProductWeight
    (fun tb : C.ReadOffset Y × Fin rank => C.mean Y tb.2) x
  exact poissonProductWeight_nonneg
    (fun tb : C.ReadOffset Y × Fin rank => C.mean_nonneg Y tb.2) x

/-- Normalization of the full product-Poisson reference law.
-/
theorem reference_hasSum (Y : ℕ) : HasSum (C.reference Y) 1 := by
  change HasSum (poissonProductWeight
    (fun tb : C.ReadOffset Y × Fin rank => C.mean Y tb.2)) 1
  exact hasSum_poissonProductWeight
    (fun tb : C.ReadOffset Y × Fin rank => C.mean_nonneg Y tb.2)

def truncation (B Y s : ℕ) (w : C.Remainder Y s) (x : C.Source Y)
    (r : C.Dilation Y) : ℝ :=
  ∑ j : ↥(Ioc 0 (C.J Y)),
    ((∏ b : Fin rank, (a b : ℝ) ^ x (C.site Y s r j, b)) * C.coefficient Y s w r j) /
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
def CoefficientIdentity : Prop :=
  ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
    ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
    ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
      (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
        (∏ b : Fin rank, (a b : ℝ) ^ C.counts Y n (C.site Y s r j, b)) *
          C.coefficient Y s (C.remainder Y s n) r j

/-- the full vector Poisson comparison required by the abstract frame.
-/
def ModelApproximation : Prop := Tendsto C.meanTV atTop (𝓝 0)
/-- the vanishing normalized remainder entropy required by the frame.
-/
def RemainderEntropy (B : ℕ) : Prop := Tendsto (C.remainderCost B) atTop (𝓝 0)

/-- the required marginal atom bound on the same
full vector reference law. The actual multi-class construction is not
yet supplied by this model carrier.
-/
def LocalAtoms {B : ℕ} (hB : 0 < B) : Prop :=
  ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
    ∀ w : C.Remainder Y s, ∀ c : JointWordAlphabet B (C.L Y) (C.D Y),
    ∀ e : C.PivotRecord Y,
      weightedEventMass (C.reference Y)
          {x | C.code hB Y s w x = c ∧ C.pivotCounts Y s w x = e} ≤
        weightedEventMass (C.reference Y) {x | C.pivotCounts Y s w x = e} *
          Real.exp (-C.score Y e)

/-- Positive part of the actual averaged information shortfall.
The reference vector and W are evaluated under the explicit coupling. -/
def CardCoverage (B : ℕ) : Prop := Tendsto (C.coverageDeficit B) atTop (𝓝 0)

structure FrameConditions (B : ℕ) : Prop where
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

end ModelData
end LambertDigits.MultiValue.Model.Exponential
