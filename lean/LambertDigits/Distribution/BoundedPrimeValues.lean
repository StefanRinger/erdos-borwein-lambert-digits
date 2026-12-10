import LambertDigits.Additive.BoundedPrimeRepeated
import LambertDigits.Additive.BoundedPrimeOrderedCollisions

/-! # Closed bounded-prime-value nonvalue and repeated-source heads

The statements below consume no correlation theorem.  The constant-prime
exact-law portion of Corollary is separate.
-/
noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Distribution

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), existence
and total mass of the actual residue densities. Source:
LambertDigits.Additive.boundedPrimeResidueDensities.
-/
theorem boundedPrimeResidueDensities {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (LambertDigits.Additive.Active.primeSet w)) :
    0 < LambertDigits.Additive.activePrimeGcd w C ∧ LambertDigits.Additive.activePrimeGcd w C ≤ C ∧
    (∀ b : ℕ,
      0 ≤ LambertDigits.Additive.shiftResidueDensity w (LambertDigits.Additive.activePrimeGcd w C) b ∧
      LambertDigits.Additive.shiftResidueDensity w (LambertDigits.Additive.activePrimeGcd w C) b ≤ 1 ∧
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal
        (fun n => (n+w n)%LambertDigits.Additive.activePrimeGcd w C=b)) atTop
        (𝓝 (LambertDigits.Additive.shiftResidueDensity w (LambertDigits.Additive.activePrimeGcd w C) b))) ∧
    (∑ b ∈ range (LambertDigits.Additive.activePrimeGcd w C),
      LambertDigits.Additive.shiftResidueDensity w (LambertDigits.Additive.activePrimeGcd w C) b)=1 :=
  LambertDigits.Additive.boundedPrimeResidueDensities hw C hC hbound hdiv

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all
phase nonvalue bounds and the summed lower natural density, with no
correlation input. Source: LambertDigits.Additive.boundedPrimeVoidBounds.
-/
theorem boundedPrimeNonvalues {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (LambertDigits.Additive.Active.primeSet w)) :
    let g := LambertDigits.Additive.activePrimeGcd w C
    (∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, ∀ b : Fin g,
      Real.exp (-(g : ℝ)*LambertDigits.Additive.shiftResidueDensity w g b)-ε ≤
        (g : ℝ)/Y*(LambertDigits.Additive.phaseDyadicVoidCount w g b Y : ℝ)) ∧
    dyadicLowerBound w (LambertDigits.Additive.phaseVoidConstant w g) ∧
    globalLowerBound w (LambertDigits.Additive.phaseVoidConstant w g) ∧
    Real.exp (-1) ≤ LambertDigits.Additive.phaseVoidConstant w g :=
  LambertDigits.Additive.boundedPrimeVoidBounds hw C hC hbound hdiv

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
explicit lower density of original sources sharing their image with a
smaller source. Source: LambertDigits.Additive.boundedPrimeRepeatedSources.
-/
theorem boundedPrimeRepeatedSources {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (LambertDigits.Additive.Active.primeSet w)) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (LambertDigits.Additive.phaseVoidConstant w (LambertDigits.Additive.activePrimeGcd w C)-ε)*X ≤
        (repeatedSources w X : ℝ) :=
  LambertDigits.Additive.boundedPrimeRepeatedSources hw C hC hbound hdiv

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
exact lower coefficient for ordered distinct original sources,
including its universal lower bound one. Source:
LambertDigits.Additive.boundedPrimeOrderedCollisions.
-/
theorem boundedPrimeOrderedCollisions {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hC : 1≤C) (hbound : ∀ p : ℕ, p.Prime → w p≤C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (LambertDigits.Additive.Active.primeSet w)) :
    let g := LambertDigits.Additive.activePrimeGcd w C
    (∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop,
      (LambertDigits.Additive.phaseCollisionConstant w g-ε)*(N : ℝ)≤(G w N : ℝ)) ∧
      1≤LambertDigits.Additive.phaseCollisionConstant w g :=
  LambertDigits.Additive.boundedPrimeOrderedCollisions hw C hC hbound hdiv

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.boundedPrimeResidueDensities
#print axioms LambertDigits.Distribution.boundedPrimeNonvalues
#print axioms LambertDigits.Distribution.boundedPrimeRepeatedSources
#print axioms LambertDigits.Distribution.boundedPrimeOrderedCollisions
