import LambertDigits.Distribution.FullyActive
import LambertDigits.Distribution.BoundedPrimeValues
import LambertDigits.Additive.ConstantPrimeLaws

/-! # Closed exact multiplicity laws for constant positive prime values -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Distribution

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the actual phase-conditioned dyadic Poisson law with all mathematical
inputs discharged. Source: LambertDigits.Additive.constantPrimeDyadicPhaseAtoms.
-/
theorem constantPrimeDyadicPhaseAtoms {w : ℕ → ℕ} (hw : additive w)
    {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c)
    (b : Fin c) (v : ℕ) :
    Tendsto (fun Y : ℝ => (c : ℝ)/Y*(LambertDigits.Additive.phaseDyadicAtomCount w c b v Y : ℝ))
      atTop (𝓝 (LambertDigits.Additive.phasePoissonAtom w c b v)) :=
  LambertDigits.Additive.constantPrimeDyadicPhaseAtoms theoremAS_fullyActive hw hc hprime b v

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the literal natural-prefix phase Poisson law, including zero-density
phases. Source: LambertDigits.Additive.constantPrimeNaturalPhaseAtoms.
-/
theorem constantPrimeNaturalPhaseAtoms {w : ℕ → ℕ} (hw : additive w)
    {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c)
    (b : Fin c) (v : ℕ) :
    Tendsto (fun X : ℝ => (c : ℝ)/X*(LambertDigits.Additive.phasePrefixAtomCount w c b v X : ℝ))
      atTop (𝓝 (LambertDigits.Additive.phasePoissonAtom w c b v)) :=
  LambertDigits.Additive.constantPrimeNaturalPhaseAtoms theoremAS_fullyActive hw hc hprime b v

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the unrestricted actual dyadic law is the equal mixture of the stated
c Poisson laws. Source: LambertDigits.Additive.constantPrimeDyadicMixture.
-/
theorem constantPrimeDyadicMixture {w : ℕ → ℕ} (hw : additive w)
    {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c) (v : ℕ) :
    Tendsto (fun Y : ℝ =>
      (((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => H w m=v)).card : ℝ)/Y)
      atTop (𝓝 ((∑ b : Fin c, LambertDigits.Additive.phasePoissonAtom w c b v)/(c : ℝ))) :=
  LambertDigits.Additive.constantPrimeDyadicMixture theoremAS_fullyActive hw hc hprime v

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the unrestricted natural-prefix law is the same equal mixture with
all fixed cuts removed. Source: LambertDigits.Additive.constantPrimeNaturalMixture.
-/
theorem constantPrimeNaturalMixture {w : ℕ → ℕ} (hw : additive w)
    {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c) (v : ℕ) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m=v))
      atTop (𝓝 ((∑ b : Fin c, LambertDigits.Additive.phasePoissonAtom w c b v)/(c : ℝ))) :=
  LambertDigits.Additive.constantPrimeNaturalMixture theoremAS_fullyActive hw hc hprime v

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.constantPrimeDyadicPhaseAtoms
#print axioms LambertDigits.Distribution.constantPrimeNaturalPhaseAtoms
#print axioms LambertDigits.Distribution.constantPrimeDyadicMixture
#print axioms LambertDigits.Distribution.constantPrimeNaturalMixture
