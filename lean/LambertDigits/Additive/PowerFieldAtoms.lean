import LambertDigits.Additive.NonlinearFieldAtoms
import LambertDigits.Additive.PowerPoissonAtomRates
import LambertDigits.Arithmetic.Model.IntensityLowerValue

/-! # The proved floor-power atom envelope in the actual nonlinear field -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
Under the original full small-part Omega cap, every reference atom of
the genuine nonlinear field has the proved floor-power Poisson envelope.
The dependent arithmetic rest is retained throughout. -/
theorem powerOmegaFieldAtomLe {alpha lambda : ℝ} (ha : 0 < alpha)
    (hlambda : 4 ≤ lambda) (cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hC : ∀ p ∈ P, omega p ≤ 1)
    (hmuLower : lambda/2 ≤ ModelImport.mean P)
    (hmuUpper : ModelImport.mean P ≤ 2*lambda) (hcap : 2*(cap : ℝ) ≤ lambda)
    (x₀ ell L Q : ℕ) (hQ : 0 < Q) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor omega 1 P hC) a)
    (read : Fin Q → ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d)
    (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hsmall : ∀ a : Fin Q, ∀ i : Fin T.card, read a (coloredOffsetEquiv T i).val →
      ArithmeticFunction.cardFactors (coloredSmallPart Q a.val (coloredOffsetEquiv T i).val) ≤ cap)
    (a : Fin Q) (i : Fin T.card) (c : Fin (ds.card*(ell-x₀))) :
    (nonlinearOmegaField (powerValue alpha) cap upper ds T P hC x₀ ell L Q hQ K read).referenceHitMass a i c ≤
      powerPoissonAtomEnvelope alpha lambda := by
  apply nonlinearOmegaFieldPoissonAtomLe (powerValue alpha) cap upper ds T P hP hC
    x₀ ell L Q hQ K read hpos
    (powerPoissonAtomEnvelopeNonneg ha (by linarith)) _ a i c
  intro a i d hd hread hdv r hr b
  let small := omega (coloredSmallPart Q a.val (coloredOffsetEquiv T i).val/d)
  have hsmall' : small ≤ cap :=
    (omega_div_le_totalFactors (Nat.gcd_pos_of_pos_left _ hQ).ne'
      (Nat.dvd_gcd (hdQ d hd) hdv)).trans (hsmall a i hread)
  have hshift : ((r+small : ℕ) : ℝ) ≤ lambda := by
    have h : r+small ≤ 2*cap := by omega
    exact (by exact_mod_cast h : ((r+small : ℕ) : ℝ) ≤ 2*(cap : ℝ)).trans hcap
  have hs := powerPoissonAtomAtScale ha hlambda hmuLower hmuUpper (r+small) b hshift
  simpa only [powerPoissonAtom,image_mass,poissonDistribution,Nat.add_assoc] using hs

end LambertDigits.Additive
