import LambertDigits.Binary.ProxyWindowData
import LambertDigits.Binary.EncodingCharacter
import LambertDigits.Foundations.Canonical.Collision.ScalesBasis

/-! Literal finite-encoding collision quantities of eq:res-collision and eq:res-excess. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding

def pureSourceCollision (r t n m : ℕ) : Prop :=
  (t : ℤ) * ((LambertDigits.Digits.Laws.omega m : ℤ) - LambertDigits.Digits.Laws.omega n) =
    (r : ℤ) * ((m : ℤ) - n)

def pureSourcePhase (r t n : ℕ) : ℤ := (-(r : ℤ) * n) % t

/-- Unordered pairs with both original sources in S. -/
def pureClassPairs (r t : ℕ) (P : ℕ → Prop) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧
    pureSourceCollision r t p.1 p.2 ∧ P p.1 ∧ P p.2)

/-- Modulus c^(rR) is exactly B^R for B=c^r. -/
def pureUnitPairs {c : ℕ} (r t R : ℕ) (U : ℕ → ℕ)
    (γ : (ZMod (c ^ (r * R)))ˣ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  pureClassPairs r t (fun n => U n ≠ 0 ∧ (U n : ZMod (c ^ (r * R))) = γ) S

def pureCodePhaseLabel {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (r t n : ℕ) : ℕ × ℤ :=
  (valuationCode tags n, pureSourcePhase r t n)

/-- The exact full-period density; periodicity proves that it is the natural density. -/
def purePaperCodeDensity {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (r t R : ℕ)
    (γ : (ZMod (c ^ (r * R)))ˣ) (φ : Fin t) : ℝ :=
  positiveLabelFrequency (pureCodePhaseLabel tags r t)
    (fun z => z.1 ≠ 0 ∧ (z.1 : ZMod (c ^ (r * R))) = γ ∧ z.2 = φ.val)
    (t * valuationPeriod sites k)

def purePaperCodeCollision {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (r t R : ℕ)
    (γ : (ZMod (c ^ (r * R)))ˣ) (u : ℝ) : ℝ :=
  ((pureUnitPairs r t R (valuationCode tags) γ (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) / u

def purePaperCodeCenter {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (r t R : ℕ)
    (γ : (ZMod (c ^ (r * R)))ˣ) : ℝ :=
  (t : ℝ) / (2 * r) * ∑ φ : Fin t, (purePaperCodeDensity tags r t R γ φ) ^ 2

/-- The positive part is taken after all physical source phases of each unit class are included. -/
def purePaperCodeExcess {sites S₀ : Finset ℕ} {k c : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (r t R : ℕ) (Y : ℝ) : ℝ :=
  LambertDigits.Collision.dilationMean (fun u =>
    ∑ γ : (ZMod (c ^ (r * R)))ˣ,
      max 0 (purePaperCodeCollision tags r t R γ u - purePaperCodeCenter tags r t R γ)) Y

def PureEncodedExcessAllScales {sites S₀ : Finset ℕ} {k c : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (r t : ℕ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → Tendsto (purePaperCodeExcess tags r t R) atTop (𝓝 0)

/-- Exactly one fixed tag family for every P,k, as in the paper's conditional corollary. -/
def PaperAllScaleExcess {c r t : ℕ} [NeZero c] (d : GeneralLocalData (c ^ t))
    (tags : ∀ P k : ℕ, PrimeTags (ValuationActiveTag P.primesLE d.S₀ k) c) : Prop :=
  ∀ P k : ℕ, 2 ≤ P → 2 ≤ k → (∀ p ∈ d.S₀, p ≤ P) →
    PureEncodedExcessAllScales (tags P k) r t

end LambertDigits.Certificates
