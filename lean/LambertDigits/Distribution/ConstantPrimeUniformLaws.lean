import LambertDigits.Distribution.FullyActive
import LambertDigits.Additive.ConstantPrimeUniformLaws

/-! # Closed common thresholds in all constant-prime Poisson laws -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Distribution

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the actual dyadic phase laws have one scale threshold for all phases
and multiplicities. Source: LambertDigits.Additive.constantPrimeDyadicAtomsUniform.
-/
theorem constantPrimeDyadicAtomsUniform {w : ℕ → ℕ} (hw : additive w)
    {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ b : Fin c, ∀ v : ℕ,
      |(c : ℝ)/Y*(LambertDigits.Additive.phaseDyadicAtomCount w c b v Y : ℝ)-
        LambertDigits.Additive.phasePoissonAtom w c b v|<ε :=
  LambertDigits.Additive.constantPrimeDyadicAtomsUniform theoremAS_fullyActive hw hc hprime ε hε

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the actual natural-prefix phase laws have one scale threshold for all
phases and multiplicities. Source: LambertDigits.Additive.constantPrimeNaturalAtomsUniform.
-/
theorem constantPrimeNaturalAtomsUniform {w : ℕ → ℕ} (hw : additive w)
    {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀ b : Fin c, ∀ v : ℕ,
      |(c : ℝ)/X*(LambertDigits.Additive.phasePrefixAtomCount w c b v X : ℝ)-
        LambertDigits.Additive.phasePoissonAtom w c b v|<ε :=
  LambertDigits.Additive.constantPrimeNaturalAtomsUniform theoremAS_fullyActive hw hc hprime ε hε

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the actual unrestricted dyadic Poisson mixture has one threshold for
all multiplicities. Source: LambertDigits.Additive.constantPrimeDyadicMixtureUniform.
-/
theorem constantPrimeDyadicMixtureUniform {w : ℕ → ℕ} (hw : additive w)
    {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ v : ℕ,
      |(((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => H w m=v)).card : ℝ)/Y-
        (∑ b : Fin c, LambertDigits.Additive.phasePoissonAtom w c b v)/(c : ℝ)|<ε :=
  LambertDigits.Additive.constantPrimeDyadicMixtureUniform theoremAS_fullyActive hw hc hprime ε hε

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the actual unrestricted natural-prefix Poisson mixture has one
threshold for all multiplicities.
Source: LambertDigits.Additive.constantPrimeNaturalMixtureUniform.
-/
theorem constantPrimeNaturalMixtureUniform {w : ℕ → ℕ} (hw : additive w)
    {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℕ,
      |LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m=v) X-
        (∑ b : Fin c, LambertDigits.Additive.phasePoissonAtom w c b v)/(c : ℝ)|<ε :=
  LambertDigits.Additive.constantPrimeNaturalMixtureUniform theoremAS_fullyActive hw hc hprime ε hε

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.constantPrimeDyadicAtomsUniform
#print axioms LambertDigits.Distribution.constantPrimeNaturalAtomsUniform
#print axioms LambertDigits.Distribution.constantPrimeDyadicMixtureUniform
#print axioms LambertDigits.Distribution.constantPrimeNaturalMixtureUniform
