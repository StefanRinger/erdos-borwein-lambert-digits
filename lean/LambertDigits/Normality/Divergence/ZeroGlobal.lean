import LambertDigits.Normality.Divergence.ZeroEvents
import LambertDigits.Normality.Divergence.ZeroHeightMean
import LambertDigits.Normality.Divergence.ZeroSieveScales
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Global

/-! # The literal global event and the active window -/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry

/-- Paper: app:zero-blocks (Appendix F.4). Literal active-scale construction.
-/
def heightBudget {a : ℕ} (d : MStarDataDiv a) (c : ℕ) : ℝ :=
  Real.log d.growthConstant / Real.log (c : ℝ) +
    (Real.log d.K / Real.log (c : ℝ)) *
      (3 + ∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1))

/-- Paper: app:zero-blocks (Appendix F.4). Literal active-scale construction.
-/
theorem heightBudget_nonneg {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c) :
    0 ≤ heightBudget d c := by
  have hC := Real.log_nonneg d.one_le_growthConstant
  have hK := Real.log_nonneg (by linarith [d.two_le_K] : 1 ≤ d.K)
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hlogc := Real.log_nonneg hcR
  have hs : 0 ≤ ∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1) := by
    apply sum_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (d.S₀_prime p hp).two_le
    exact div_nonneg (by norm_num) (by linarith)
  unfold heightBudget
  positivity

/-- Paper: app:zero-blocks (Appendix F.4). Literal active-scale construction.
-/
theorem residueHeightMeanBound_eq {a : ℕ} (d : MStarDataDiv a) (c : ℕ) :
    d.residueHeightMeanBound c = 1 + heightBudget d c := by
  unfold MStarDataDiv.residueHeightMeanBound heightBudget
  ring

/-- Paper: app:zero-blocks (Appendix F.4). Literal active-scale construction.
-/
def paperWindow {a : ℕ} (d : MStarDataDiv a) (c r t : ℕ) (ε η : ℝ) (L N : ℕ) : ZeroWindow where
  L := L
  L₀ := Parameter.padding (c ^ t) ε
  Δ := Parameter.buffer ε t r L
  w := zeroSmallCutoff d.P₀ N
  z := ⌊(N : ℝ) ^ ((Parameter.level L : ℝ)⁻¹)⌋₊
  S := zeroSiteCount d.P₀ (c ^ t) η N
  cut := (N : ℝ) ^ Parameter.theta L

/-- Paper: app:zero-blocks (Appendix F.4). Literal active-scale construction.
-/
def mainTerm {c r : ℕ} (d : MStarDataDiv (c ^ r)) (t : ℕ) (ε : ℝ) (L : ℕ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-(1 + Parameter.delta ε) *
    Parameter.averagedHits (c ^ t) ε (supportDensity d.coeff) (heightBudget d c) t r L)

/-- Paper: app:zero-blocks (Appendix F.4). Literal active-scale construction.
-/
theorem actual_event_lower_of_good_and_exception
    {c r t L : ℕ} (d : MStarDataDiv (c ^ r)) (hc : 2 ≤ c) (ht : 1 ≤ t)
    (f : ℕ → ZeroWindow) (b e : ℝ)
    (hL : ∀ N, (f N).L = L)
    (hgeom : ∀ᶠ N : ℕ in atTop,
      (f N).w ≤ (f N).z ∧ ∀ p ∈ d.S₀, p ≤ (f N).w)
    (hgood : ∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℕ in atTop,
      b - τ ≤ dyadicFrequency ((f N).good d c r t) N)
    (hbad : ∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℕ in atTop,
      dyadicFrequency ((f N).exceptional d t) N ≤ e + τ) :
    b - e ≤ lowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) d.coeff) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ d.coeff n) →
        b - e ≤ lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) d.coeff) L)) := by
  have hfreq (A : ℕ → Prop)
      (ha : ∀ᶠ N : ℕ in atTop, ∀ n,
        (f N).good d c r t n → ¬(f N).exceptional d t n → A n) :
      b - e ≤ lowerFrequency A := by
    apply le_lowerFrequency_of_approximations
    intro τ hτ
    filter_upwards [hgood (τ / 2) (by linarith), hbad (τ / 2) (by linarith), ha]
      with N hg hb haN
    have hremove := frequency_sub_exception_le ((f N).good d c r t)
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

#check @heightBudget
#print axioms heightBudget
#check @heightBudget_nonneg
#print axioms heightBudget_nonneg
#check @residueHeightMeanBound_eq
#print axioms residueHeightMeanBound_eq
#check @paperWindow
#print axioms paperWindow
#check @mainTerm
#print axioms mainTerm
#check @actual_event_lower_of_good_and_exception
#print axioms actual_event_lower_of_good_and_exception

end LambertDigits.Normality.Divergence
