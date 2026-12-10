import LambertDigits.Binary.FiniteDensities
import LambertDigits.Binary.FiniteWeights
import LambertDigits.Binary.ProxyIdentity

/-!
# Literal finite marked proxy windows

These are the exact finite-dimensional hitting statistics required for the
finite-cutoff circle argument. A label records the retained valuation data
and the original source residue. Counts retain every positive source in the
height fibre. The rate is its actual natural label density times t/r and
the exact lattice congruence. The input is a finite joint characteristic
limit, not a circle law or a normality assertion.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Binary
open FiniteEncoding

abbrev FiniteProxyLabel {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k q : ℕ) :=
  FiniteValuationConfig sites d.S₀ k × Fin q

def finiteProxyLabelHolds {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k q n : ℕ) (γ : FiniteProxyLabel d sites k q) : Prop :=
  finiteValuationConfig sites d.S₀ k n = γ.1 ∧ n % q = γ.2.val

def finiteProxyDensity {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k q : ℕ) (γ : FiniteProxyLabel d sites k q) : ℝ :=
  positiveLabelFrequency (finiteValuationLabel sites d.S₀ k q)
    (fun z => z = (γ.1, γ.2.val)) (q * valuationPeriod sites k)

theorem finiteProxyDensity_nonneg {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k q : ℕ) (γ : FiniteProxyLabel d sites k q) :
    0 ≤ finiteProxyDensity d sites k q γ :=
  positiveLabelFrequency_nonneg _ _ _

theorem finiteProxyDensity_frequency {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (k : ℕ) {q : ℕ} (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (γ : FiniteProxyLabel d sites k q) :
    Tendsto (positiveLabelFrequency (finiteValuationLabel sites d.S₀ k q)
      (fun z => z = (γ.1, γ.2.val))) atTop
      (𝓝 (finiteProxyDensity d sites k q γ)) :=
  finiteValuationLabel_frequency_tendsto k hq hprime _

def finiteProxyWeight {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k q : ℕ) (γ : FiniteProxyLabel d sites k q) : ℚ :=
  weightOnConfig d sites k γ.1

def finiteProxyCount {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k m : ℕ) (j : ℤ) (ρ : Fin r)
    (γ : FiniteProxyLabel d sites k (phasePeriod r t)) : ℕ :=
  Nat.card {n : ℕ // 0 < n ∧ proxyHeight r t n = (m : ℤ) + j ∧
    proxySubcell r t n = ρ.val ∧ finiteProxyLabelHolds d sites k (phasePeriod r t) n γ}

def finiteProxyRate {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) (j : ℤ) (ρ : Fin r)
    (γ : FiniteProxyLabel d sites k (phasePeriod r t)) : ℝ≥0 :=
  if Int.ModEq (t : ℤ) ((ρ.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + j))
      (-(r : ℤ) * γ.2.val)
  then Real.toNNReal ((t : ℝ) / r * finiteProxyDensity d sites k (phasePeriod r t) γ)
  else 0

def finiteProxyWindowArgument {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (J : Finset ℤ)
    (θ : J → Fin r → FiniteProxyLabel d sites k (phasePeriod r t) → ℝ) (m : ℕ) : ℝ :=
  ∑ j : J, ∑ ρ : Fin r, ∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
    θ j ρ γ * finiteProxyCount d sites k m j.val ρ γ

def finiteProxyWindowMean {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) (J : Finset ℤ)
    (θ : J → Fin r → FiniteProxyLabel d sites k (phasePeriod r t) → ℝ) (Y : ℝ) : ℂ :=
  (phasePeriod r t : ℂ) / (Y : ℂ) *
    ∑ m ∈ phasePositions (phasePeriod r t) ψ Y,
      LambertDigits.Digits.Laws.phaseChar (finiteProxyWindowArgument d sites k J θ m)

def finiteProxyWindowLimit {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) (J : Finset ℤ)
    (θ : J → Fin r → FiniteProxyLabel d sites k (phasePeriod r t) → ℝ) : ℂ :=
  Complex.exp (∑ j : J, ∑ ρ : Fin r, ∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
    (finiteProxyRate d sites k ψ j.val ρ γ : ℂ) * (LambertDigits.Digits.Laws.phaseChar (θ j ρ γ) - 1))

/-- The one common full-density set supports all finite joint characteristic
limits, all original phases, and all real test weights. -/
def FiniteProxyHittingLaw {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) : Prop :=
  ∃ 𝒴 : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet 𝒴 ∧
    ∀ ψ : ℕ, ψ < phasePeriod r t → ∀ J : Finset ℤ,
      ∀ θ : J → Fin r → FiniteProxyLabel d sites k (phasePeriod r t) → ℝ,
        Tendsto (finiteProxyWindowMean d sites k ψ J θ) (atTop ⊓ 𝓟 𝒴)
          (𝓝 (finiteProxyWindowLimit d sites k ψ J θ))

#print axioms finiteProxyDensity_frequency

end LambertDigits.Binary
