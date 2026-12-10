import LambertDigits.MultiValue.Model.Resonant.Events
import LambertDigits.Normality.Divergence.ZeroGlobal

/-! # Literal global resonant parameters and deterministic frequency transfer -/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical
namespace LambertDigits.MultiValue.Model.Resonant
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry

/-- the exact unchanged signed residue-height budget.
-/
abbrev heightBudget {c R : ℕ} (d : Data c R) : ℝ := LambertDigits.Normality.Divergence.heightBudget d.model c

/-- the height budget is nonnegative.
-/
theorem heightBudget_nonneg {c R : ℕ} (d : Data c R) : 0 ≤ heightBudget d :=
  LambertDigits.Normality.Divergence.heightBudget_nonneg d.model d.base_ge_two

/-- the actual height mean has the stated budget.
-/
theorem residueHeightMeanBound_eq {c R : ℕ} (d : Data c R) :
    d.residueHeightMeanBound = 1 + heightBudget d :=
  LambertDigits.Normality.Divergence.residueHeightMeanBound_eq d.model c

/-- fixed block parameters and the genuine active
scale, with the largest class exponent in the buffer.
-/
def paperWindow {c R : ℕ} (d : Data c R) (t : ℕ) (ε η : ℝ) (L N : ℕ) : ZeroWindow where
  L := L
  L₀ := Parameter.padding (c ^ t) ε
  Δ := Parameter.buffer ε t R L
  w := LambertDigits.Normality.Divergence.zeroSmallCutoff d.P₀ N
  z := ⌊(N : ℝ) ^ ((Parameter.level L : ℝ)⁻¹)⌋₊
  S := LambertDigits.Normality.Divergence.zeroSiteCount d.P₀ (c ^ t) η N
  cut := (N : ℝ) ^ Parameter.theta L

/-- the literal support-sensitive exponential main term.
-/
def mainTerm {c R : ℕ} (d : Data c R) (t : ℕ) (ε : ℝ) (L : ℕ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-(1 + Parameter.delta ε) *
    Parameter.averagedHits (c ^ t) ε (supportDensity d.coeff) (heightBudget d) t R L)

/-- the true deterministic event transfers the good
class probability after deleting the actual exceptional sets.
-/
theorem actual_event_lower_of_good_and_exception
    {c r t L : ℕ} (d : Data c r) (hc : 2 ≤ c) (ht : 1 ≤ t)
    (f : ℕ → ZeroWindow) (b e : ℝ)
    (hL : ∀ N, (f N).L = L)
    (hgeom : ∀ᶠ N : ℕ in atTop,
      (f N).w ≤ (f N).z ∧ ∀ p ∈ d.S₀, p ≤ (f N).w)
    (hgood : ∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℕ in atTop,
      b - τ ≤ dyadicFrequency ((f N).good d t) N)
    (hbad : ∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℕ in atTop,
      dyadicFrequency ((f N).exceptional d t) N ≤ e + τ) :
    b - e ≤ lowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) d.coeff) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ d.coeff n) →
        b - e ≤ lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) d.coeff) L)) := by
  have hfreq (A : ℕ → Prop)
      (ha : ∀ᶠ N : ℕ in atTop, ∀ n,
        (f N).good d t n → ¬(f N).exceptional d t n → A n) :
      b - e ≤ lowerFrequency A := by
    apply le_lowerFrequency_of_approximations
    intro τ hτ
    filter_upwards [hgood (τ / 2) (by linarith), hbad (τ / 2) (by linarith), ha]
      with N hg hb haN
    have hremove := frequency_sub_exception_le ((f N).good d t)
      ((f N).exceptional d t) A N haN
    linarith
  constructor
  · apply hfreq
    filter_upwards [hgeom] with N hN
    intro n hg hx
    simpa only [hL N] using ((f N).deterministic d hc t n ht hN.1 hN.2 hx hg).1
  · intro hnonneg
    apply hfreq
    filter_upwards [hgeom] with N hN
    intro n hg hx
    simpa only [hL N] using ((f N).deterministic d hc t n ht hN.1 hN.2 hx hg).2 hnonneg

end LambertDigits.MultiValue.Model.Resonant
