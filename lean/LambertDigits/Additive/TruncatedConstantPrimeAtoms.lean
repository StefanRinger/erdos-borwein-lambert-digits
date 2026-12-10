import LambertDigits.Additive.TruncatedPhaseAtoms
import LambertDigits.Additive.ConstantPrimeArcCollision

/-! # Closed phase Poisson laws of a fixed constant-prime truncation -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every fixed genuine prime-preserving cut with constant positive prime
value has its stated phase Poisson law on all real dyadic intervals.
The source collision input is discharged by the proved c-arc argument. -/
theorem truncatedConstantPrimeDyadicAtoms (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (w : ℕ → ℕ) {c : ℕ} (hc : 0 < c) (P k : ℕ) (hk : 1 ≤ k)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (b : Fin c) (v : ℕ) :
    Tendsto (fun Y : ℝ =>
      (c : ℝ)/Y*(phaseDyadicAtomCount (primePreservingTruncation w P k) c b v Y : ℝ))
      atTop (𝓝 (phasePoissonAtom (primePreservingTruncation w P k) c b v)) := by
  have hs : Summable (primeResidueErrorWeight w c) := by
    rw [constantPrimeResidueErrorZero w c hprime]
    exact summable_zero
  exact truncatedPhaseDyadicAtomsOfCollisionLimit w c P k
    (fun p hp => (hprime p hp).le) hc hk
    (constantPrimeActiveDivergence w hc hprime) hc hs
    (constantPrimeCollisionTendsto hAS hc P k hk hprime) b v

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The same fixed constant-prime cut has the actual conditional Poisson
atom law on every positive real prefix, including zero-density phases. -/
theorem truncatedConstantPrimePrefixAtoms (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (w : ℕ → ℕ) {c : ℕ} (hc : 0 < c) (P k : ℕ) (hk : 1 ≤ k)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (b : Fin c) (v : ℕ) :
    Tendsto (fun X : ℝ =>
      (c : ℝ)/X*(phasePrefixAtomCount (primePreservingTruncation w P k) c b v X : ℝ))
      atTop (𝓝 (phasePoissonAtom (primePreservingTruncation w P k) c b v)) :=
  phaseAtomPrefixOfDyadic _ hc b v _
    (truncatedConstantPrimeDyadicAtoms hAS w hc P k hk hprime b v)

end LambertDigits.Additive.Active
