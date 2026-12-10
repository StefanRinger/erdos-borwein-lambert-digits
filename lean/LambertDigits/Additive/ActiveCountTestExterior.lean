import LambertDigits.Additive.PhaseCountExterior
import LambertDigits.Additive.ActiveCountTestRestoration
import LambertDigits.Additive.ActiveExteriorRates
import LambertDigits.Additive.PrimePreservingActive

/-! # Vanishing actual exterior-source error for every bounded count test -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Prime preservation keeps every literal active scale and source mean
unchanged when transporting a test of the actual new source count. -/
theorem primePreservingInnerCountSample {f w : ℕ → ℕ}
    (hprime : ∀ p : ℕ, p.Prime → f p=w p) (C' : ℝ) (g : ℕ)
    (η Y : ℝ) (b : Fin g) (φ : ℕ → ℝ) :
    innerCountSampleMean f C' g η b φ Y =
      samplesMean (sampleScale w Y) (modulus w Y) (fun n =>
        arithmeticPhaseCountMean f (phaseWordSet w η Y) (margin w C' Y)
          (wordLength w C' g Y) (phaseReadLength w C' g Y) n n g b φ) := by
  unfold innerCountSampleMean phaseWordSet phaseReadLength
  simp only [primePreservingSampleScale hprime,primePreservingModulus hprime,
    primePreservingDilation hprime,primePreservingMargin hprime,primePreservingWordLength hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual inner count test differs from its true H-output test by at
most the actual original exterior-source cost, with exact phase factor g. -/
theorem primePreservingInnerCountSubOutputExterior {f w : ℕ → ℕ}
    (hprime : ∀ p : ℕ, p.Prime → f p=w p) (C' : ℝ) {g : ℕ} (hg : 0 < g)
    {η Y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hx : margin w C' Y < wordLength w C' g Y)
    (b : Fin g) (φ : ℕ → ℝ) (hφ0 : ∀ n, 0 ≤ φ n) (hφ1 : ∀ n, φ n ≤ 1) :
    |innerCountSampleMean f C' g η b φ Y-
      phaseOutputSampleMean (fun m => φ (H f m)) (sampleScale w Y) (modulus w Y)
        (phaseWordSet w η Y) (margin w C' Y) (wordLength w C' g Y) g b| ≤
          (g : ℝ)*exteriorCellMean f w C' g η Y := by
  rw [primePreservingInnerCountSample hprime]
  exact arithmeticPhaseCountSampleSubOutputExterior f (phaseWordSet w η Y)
    (dilations_nonempty (dilationPos w Y) hη hη1) (margin w C' Y)
    (wordLength w C' g Y) (phaseReadLength w C' g Y) (modulus w Y) (sampleScale w Y)
    (modulusPos w Y) hg hx (phaseLengthDivisible w C' g Y) b φ hφ0 hφ1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every bounded H-test of a fixed prime-preserving truncation has vanishing
two-sided exterior recovery error, uniformly in its phase and test. -/
theorem truncatedInnerCountTestOutputEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hk : 1 ≤ k) {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ b : Fin g, ∀ φ : ℕ → ℝ,
      (∀ n, 0 ≤ φ n) → (∀ n, φ n ≤ 1) →
      |innerCountSampleMean (primePreservingTruncation w P k) (primePreservingBound w C P k) g η b φ Y-
        phaseOutputSampleMean (fun m => φ (H (primePreservingTruncation w P k) m))
          (sampleScale w Y) (modulus w Y) (phaseWordSet w η Y)
          (margin w (primePreservingBound w C P k) Y)
          (wordLength w (primePreservingBound w C P k) g Y) g b| ≤ ε := by
  have hprime : ∀ p : ℕ, p.Prime → primePreservingTruncation w P k p=w p :=
    fun p hp => primePreservingTruncationPrime w P hk hp
  have hzero := (exteriorCellMeanTendsto hdiv C P k hC hg hη hηhalf).const_mul (g : ℝ)
  simp only [mul_zero] at hzero
  filter_upwards [phaseLengthPositiveEventually hdiv (primePreservingBound w C P k) hg,
    hzero.eventually (gt_mem_nhds hε)] with Y hx herr b φ hφ0 hφ1
  exact (primePreservingInnerCountSubOutputExterior hprime (primePreservingBound w C P k)
    hg hη (by linarith) hx b φ hφ0 hφ1).trans herr.le

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual field of the fixed truncation restores every bounded true
H-output test under the unchanged original AP source with arbitrarily
small error, uniformly in its genuine coupling, phase and test. -/
theorem truncatedColoredFieldOutputTestEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hk : 1 ≤ k) {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) (ε : ℝ) (hε : 0 < ε) :
    let f := primePreservingTruncation w P k
    let B := primePreservingBound w C P k
    let hCf : ∀ p : ℕ, p.Prime → f p ≤ C :=
      fun p hp => (primePreservingTruncationPrime w P hk hp).trans_le (hC p hp)
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings f C B g hCf Y,
      ∀ b : Fin g, ∀ φ : ℕ → ℝ, (∀ n, 0 ≤ φ n) → (∀ n, φ n ≤ 1) →
      |singleCellTestMean (coloredField f C B hCf hg η Y K
          (fun a => ¬smallSaturationFailure f B g Y a.val) b) φ-
        phaseOutputSampleMean (fun m => φ (H f m)) (sampleScale w Y) (modulus w Y)
          (phaseWordSet w η Y) (margin w B Y) (wordLength w B g Y) g b| ≤ ε := by
  intro f B hCf
  have hprime : ∀ p : ℕ, p.Prime → f p=w p :=
    fun p hp => primePreservingTruncationPrime w P hk hp
  have hf : additive f := primePreservingTruncationAdditive w P k
  have hdivf := primePreservingDivergence hprime hdiv
  filter_upwards [coloredFieldInnerCountTestEventually hf C B hCf hdivf hg hη hηhalf (ε/2) (by linarith),
    truncatedInnerCountTestOutputEventually hdiv C P k hC hk hg hη hηhalf (ε/2) (by linarith)]
    with Y hfield houter K b φ hφ0 hφ1
  have h1 := hfield K b φ hφ0 hφ1
  have h2 := houter b φ hφ0 hφ1
  exact (abs_sub_le _ (innerCountSampleMean f B g η b φ Y) _).trans
    (by linarith)

end LambertDigits.Additive.Active
