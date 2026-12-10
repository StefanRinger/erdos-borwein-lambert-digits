import LambertDigits.Additive.ColoredPoissonBudget
import LambertDigits.Additive.ActiveWindowLimits

/-! # Vanishing reference atoms at the literal active prime scale -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators Topology

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the model's
literal window mean equals the already proved active mean. -/
theorem activeWindowMeanEq (w : ℕ → ℕ) (Y : ℝ) :
    mean (Active.primeWindow w Y) = Active.windowMass w Y := by
  simp only [mean, Active.windowMass, one_div]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), bounded prime
values restrict to the actual active window at every real scale. -/
theorem activeWindowColorBound {w : ℕ → ℕ} {C : ℕ}
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (Y : ℝ) :
    ∀ p ∈ Active.primeWindow w Y, w p ≤ C := by
  intro p hp
  exact hC p (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every prime
of the genuine active window belongs to a nonzero colour. -/
theorem activeWindowColorNonzero (w : ℕ → ℕ) (Y : ℝ) :
    ∀ p ∈ Active.primeWindow w Y, w p ≠ 0 := by
  intro p hp
  have hcast : (w p : ℤ) ≠ 0 := (Finset.mem_filter.mp hp).2.2
  exact fun h => hcast (by simp only [h, Nat.cast_zero])

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the weighted
Poisson law uses the literal active window and its literal colour means. -/
def activeWeightedColorPoissonLaw (w : ℕ → ℕ) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (Y : ℝ) : DiscreteDistribution ℕ :=
  weightedColorPoissonLaw w C (Active.primeWindow w Y) (activeWindowColorBound hC Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a uniform
explicit reference-atom envelope at the actual active prime scale. -/
def activePoissonAtomEnvelope (w : ℕ → ℕ) (C : ℕ) (Y : ℝ) : ℝ :=
  2 * Real.sqrt (C : ℝ) / Real.sqrt (Active.windowMass w Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the reference
atom envelope tends to zero without any lower density for active primes. -/
theorem activePoissonAtomEnvelopeTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) (C : ℕ) :
    Tendsto (activePoissonAtomEnvelope w C) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (Active.activeWindowTendsto hdiv))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all weighted
colour atoms obey the same envelope on every sufficiently large real scale. -/
theorem activePoissonAtomBoundEventually {w : ℕ → ℕ} {C : ℕ}
    (hCpos : 0 < C) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    ∀ᶠ Y : ℝ in atTop, ∀ y : ℕ,
      (activeWeightedColorPoissonLaw w C hC Y).mass y ≤
        activePoissonAtomEnvelope w C Y := by
  filter_upwards [(Active.activeWindowTendsto hdiv).eventually_ge_atTop (2 * C)]
    with Y hY y
  have hm : 2 * (C : ℝ) ≤ mean (Active.primeWindow w Y) := by
    simpa only [activeWindowMeanEq] using hY
  simpa only [activeWeightedColorPoissonLaw, activePoissonAtomEnvelope,
    activeWindowMeanEq] using
    weightedColorPoissonAtomLeNormalized w C hCpos (Active.primeWindow w Y)
      (activeWindowColorBound hC Y) (activeWindowColorNonzero w Y) hm y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
weighted Poisson law has uniformly vanishing atoms through all real scales. -/
theorem activePoissonAtomsUniform {w : ℕ → ℕ} {C : ℕ}
    (hCpos : 0 < C) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ y : ℕ,
      (activeWeightedColorPoissonLaw w C hC Y).mass y ≤ ε := by
  have hsmall := (activePoissonAtomEnvelopeTendsto hdiv C).eventually (gt_mem_nhds hε)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp
    ((activePoissonAtomBoundEventually hCpos hC hdiv).and hsmall)
  exact ⟨Y₀, fun Y hY y => ((hY₀ Y hY).1 y).trans (hY₀ Y hY).2.le⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
budget reference marginals are uniformly small for every coupled rest,
using the literal cap and upper prime boundary of the active construction. -/
theorem activeBudgetReferenceAtomsUniform {w : ℕ → ℕ} {C : ℕ}
    (hCpos : 0 < C) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ (T : Finset ℕ) (N ξ : ℝ) (Q : ℕ) (a : Fin Q)
      (K : ColorModelCoupling N ξ Q T (Active.primeWindow w Y)
        (valueColor w C (Active.primeWindow w Y) (activeWindowColorBound hC Y)) a)
      (read : Offset T → Prop) (i : Fin T.card) (y : ℕ),
      ((coloredBudgetData w C (Active.cap w Y) (Active.windowUpper w Y)
        T (Active.primeWindow w Y) (activeWindowColorBound hC Y) K read).q i).mass y ≤ ε := by
  obtain ⟨Y₀, hY₀⟩ := activePoissonAtomsUniform hCpos hC hdiv ε hε
  refine ⟨Y₀, ?_⟩
  intro Y hY T N ξ Q a K read i y
  exact DiscreteDistribution.additions_image_atom_le _ _ ε (hY₀ Y hY) y

end LambertDigits.Additive
