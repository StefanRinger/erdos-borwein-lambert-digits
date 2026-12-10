import LambertDigits.Additive.ActiveColoredKernel
import LambertDigits.Additive.ActivePoissonCriterion
import LambertDigits.Additive.ConstantPrimeResidues

/-! # The single-cell Poisson kernel for the literal coloured phase fields

No geometric or analytic kernel assumptions remain.  The two arithmetic
inputs are the actual first-moment error and the actual positive pair
excess of the same original field.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine active field has the uniform one-cell Poisson approximation
once its two literal normalized moments are within the prescribed error. -/
theorem coloredFieldSingleCellPoissonEventually {w : ℕ → ℕ} (hw : additive w)
    (C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hCpos : 0 < C) (hCs : 1 ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop, ∀ b : Fin g,
      |(coloredField w C Csmall hC hg η Y K good b).b-β| ≤ δ →
      max 0 ((coloredField w C Csmall hC hg η Y K good b).Ptwo /
        phaseFieldCellCount w Csmall g η Y-β^2) ≤ δ →
      ∀ theta : ℝ,
        singleCellPoissonError (coloredField w C Csmall hC hg η Y K good b) β theta ≤ ε := by
  obtain ⟨A,hA,hready⟩ :=
    coloredFieldKernelBoundsEventually hw C Csmall hC hCpos hCs hpow hdiv hg hη hηhalf
  obtain ⟨δ,hδ,Y₀,hkernel⟩ := activeSingleCellPoissonCriterion hdiv hCpos A Csmall (2*g) β
    hA.le (Nat.cast_nonneg _) (by positivity) hβ ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hready,eventually_ge_atTop Y₀] with Y hready hY K good b hb hp theta
  obtain ⟨hJ,hI,hc,hm,hfields⟩ := hready
  obtain ⟨hgeo,hK,hq⟩ := hfields K good b
  exact hkernel Y hY (coloredField w C Csmall hC hg η Y K good b)
    (phaseIncidenceCount w Csmall g η Y) (2*(Csmall*readSmallFactorCap w Y)+1)
    (readMultiplicityCap w Y) (coloredFieldMultiplicity w Csmall g η Y good)
    hgeo hJ hI hc hm hK hq hb hp theta

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Constant positive prime values activate all primes, so their reciprocal
scale diverges without an additional divergence hypothesis. -/
theorem constantPrimeActiveDivergence (w : ℕ → ℕ) {c : ℕ} (hc : 0 < c)
    (hprime : ∀ p : ℕ, p.Prime → w p = c) :
    LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w) := by
  apply (LambertDigits.Normality.Divergence.activePrimeDivergence_iff_not_summable (fun p hp => hp.1)).mpr
  intro hs
  apply constantPrimeColorNotSummable w c hprime
  have hind := (summable_subtype_iff_indicator
    (s := primeSet w) (f := fun p : ℕ => (1 : ℝ)/(p : ℝ))).mp hs
  apply hind.congr
  intro p
  by_cases hp : p.Prime
  · simp [primeSet,Set.indicator,primeColorWeight,hp,hprime p hp,hc.ne',one_div]
  · simp [primeSet,Set.indicator,primeColorWeight,hp]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
For prime value c, the actual phase rate is c times its source-image
residue density, including phases with zero density.  Every auxiliary
kernel hypothesis and the active divergence are already proved. -/
theorem constantPrimeFieldSingleCellPoissonEventually {w : ℕ → ℕ} (hw : additive w)
    (c Csmall : ℕ) (hc : 2 ≤ c) (hprime : ∀ p : ℕ, p.Prime → w p = c)
    (hCs : 1 ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (b : Fin c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ K : ColoredFieldCouplings w c Csmall c (fun p hp => (hprime p hp).le) Y,
      ∀ good : Fin (modulus w Y) → Prop,
      |(coloredField w c Csmall (fun p hp => (hprime p hp).le) (by omega) η Y K good b).b-
        (c : ℝ)*shiftResidueDensity w c b| ≤ δ →
      max 0 ((coloredField w c Csmall (fun p hp => (hprime p hp).le) (by omega) η Y K good b).Ptwo /
        phaseFieldCellCount w Csmall c η Y-((c : ℝ)*shiftResidueDensity w c b)^2) ≤ δ →
      ∀ theta : ℝ,
        singleCellPoissonError
          (coloredField w c Csmall (fun p hp => (hprime p hp).le) (by omega) η Y K good b)
          ((c : ℝ)*shiftResidueDensity w c b) theta ≤ ε := by
  have hc0 : 0 < c := by omega
  have hs : Summable (primeResidueErrorWeight w c) := by
    rw [constantPrimeResidueErrorZero w c hprime]
    exact summable_zero
  have hβ : 0 ≤ (c : ℝ)*shiftResidueDensity w c b :=
    mul_nonneg (Nat.cast_nonneg _) (shiftResidueDensityBounds hw hc0 hs b).1
  obtain ⟨δ,hδ,hkernel⟩ := coloredFieldSingleCellPoissonEventually hw c Csmall
    (fun p hp => (hprime p hp).le) hc0 hCs hpow (constantPrimeActiveDivergence w hc0 hprime)
    hc0 hη hηhalf ((c : ℝ)*shiftResidueDensity w c b) hβ ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hkernel] with Y hY K good hb hp theta
  exact hY K good b hb hp theta

end LambertDigits.Additive.Active
