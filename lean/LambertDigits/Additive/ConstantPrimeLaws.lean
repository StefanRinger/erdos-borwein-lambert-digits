import LambertDigits.Additive.TruncatedConstantPrimeAtoms
import LambertDigits.Additive.PhaseAtomLimits

/-! # Closed natural and dyadic phase Poisson laws for constant prime values

All fixed prime-power cuts have been removed.  Only the already proved
fully active correlation theorem remains as the library's AS parameter.
-/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the original additive shift with constant positive prime value has the
stated actual conditional Poisson atom on every real dyadic scale. -/
theorem constantPrimeDyadicPhaseAtoms (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : additive w) {c : ℕ} (hc : 0<c)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (b : Fin c) (v : ℕ) :
    Tendsto (fun Y : ℝ => (c : ℝ)/Y*(phaseDyadicAtomCount w c b v Y : ℝ))
      atTop (𝓝 (phasePoissonAtom w c b v)) := by
  have hs : Summable (primeResidueErrorWeight w c) := by
    rw [constantPrimeResidueErrorZero w c hprime]
    exact summable_zero
  apply phaseAtomDyadicLimitOfTruncations hw hc hs b v
  intro P hP
  exact Active.truncatedConstantPrimeDyadicAtoms hAS w hc P (2*P) (by omega) hprime b v

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the original phase atom has the same c/X-normalized ordinary natural
prefix limit, including phases of intensity zero. -/
theorem constantPrimeNaturalPhaseAtoms (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : additive w) {c : ℕ} (hc : 0<c)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (b : Fin c) (v : ℕ) :
    Tendsto (fun X : ℝ => (c : ℝ)/X*(phasePrefixAtomCount w c b v X : ℝ))
      atTop (𝓝 (phasePoissonAtom w c b v)) :=
  phaseAtomPrefixLimitOfDyadic w hc b v _
    (constantPrimeDyadicPhaseAtoms hAS hw hc hprime b v)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the unrestricted original dyadic multiplicity law is the equal mixture
of its c actual phase Poisson laws. -/
theorem constantPrimeDyadicMixture (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : additive w) {c : ℕ} (hc : 0<c)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (v : ℕ) :
    Tendsto (fun Y : ℝ =>
      (((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => H w m=v)).card : ℝ)/Y)
      atTop (𝓝 ((∑ b : Fin c, phasePoissonAtom w c b v)/(c : ℝ))) :=
  unrestrictedAtomDyadicLimitOfPhases w hc v (fun b => phasePoissonAtom w c b v)
    (fun b => constantPrimeDyadicPhaseAtoms hAS hw hc hprime b v)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the unrestricted ordinary natural law is the same equal mixture,
after removal of every prime-power truncation. -/
theorem constantPrimeNaturalMixture (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : additive w) {c : ℕ} (hc : 0<c)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (v : ℕ) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m=v))
      atTop (𝓝 ((∑ b : Fin c, phasePoissonAtom w c b v)/(c : ℝ))) :=
  unrestrictedAtomNaturalLimitOfPhases w hc v (fun b => phasePoissonAtom w c b v)
    (fun b => constantPrimeDyadicPhaseAtoms hAS hw hc hprime b v)

end LambertDigits.Additive
#print axioms LambertDigits.Additive.constantPrimeDyadicPhaseAtoms
#print axioms LambertDigits.Additive.constantPrimeNaturalPhaseAtoms
#print axioms LambertDigits.Additive.constantPrimeDyadicMixture
#print axioms LambertDigits.Additive.constantPrimeNaturalMixture
