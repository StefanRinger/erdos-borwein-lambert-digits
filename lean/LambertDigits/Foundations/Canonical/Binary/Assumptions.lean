import LambertDigits.Binary.TruncatedData
import LambertDigits.Binary.ProxyWindowData
import LambertDigits.Foundations.Canonical.Collision.Assumptions

/-! # Open named obligations for Section

These are hypotheses, never axioms. In particular `arithmeticClosure`
is not supplied by the specialized Tau endpoint. Its initial presence is not
claimed as proof progress. Later modules must discharge these exact contracts.
-/

noncomputable section
namespace LambertDigits.Binary

/-- The bounded, finite-data circle laws before the uniform limiting passage. -/
def FiniteCodeCircleLaws {c r t : ℕ} (d : GeneralLocalData (c ^ t)) : Prop :=
  ∀ P k : ℕ, 2 ≤ P → 2 ≤ k → (∀ p ∈ d.S₀, p ≤ P) →
    generalScaleLaw (r := r) (d.cut P.primesLE k)

/-- The finite-code circle conclusion, derived from literal hitting
statistics in the finite interface; it is not an independent endpoint hypothesis. -/
def finiteEncodingConnection : Prop :=
  LambertDigits.Collision.correlationImport →
    ∀ (c r t : ℕ), 2 ≤ c → 1 ≤ r → 1 ≤ t →
      ∀ d : GeneralLocalData (c ^ t), FiniteCodeCircleLaws (r := r) d

/-- The remaining arithmetic obligation: actual finite joint characteristic
laws of literal marked source counts. No circle law, full series limit,
word frequency, or nonnormality assertion is included in this hypothesis. -/
def finiteMarkedHitLaw : Prop :=
  LambertDigits.Collision.correlationImport →
    ∀ (c r t : ℕ), 2 ≤ c → 1 ≤ r → 1 ≤ t →
      ∀ d : GeneralLocalData (c ^ t),
        ∀ P k : ℕ, 2 ≤ P → 2 ≤ k → (∀ p ∈ d.S₀, p ≤ P) →
          FiniteProxyHittingLaw (r := r) d P.primesLE k

def arithmeticClosure : Prop :=
  LambertDigits.Collision.correlationImport →
    ∀ (c r t : ℕ), 2 ≤ c → 1 ≤ r → 1 ≤ t →
      ∀ d : GeneralLocalData (c ^ t),
        generalScaleLaw (r := r) d

end LambertDigits.Binary
