import LambertDigits.Foundations.Canonical.Resonance_Geometry.Events
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Parameter

/-!
# The literal global bookkeeping, before the arithmetic estimates

The two N-estimates used below concern the actual no-hit/weighted-tail event
and the actual four exceptions.  Neither contains a zero-block conclusion.
The arithmetic estimates are kept separate in `Assumptions` until discharged.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks

def heightBudget {a : ℕ} (d : MStarData a) (c : ℕ) : ℝ :=
  Real.log d.C₀ / Real.log (c : ℝ) +
    (Real.log d.K / Real.log (c : ℝ)) *
      (3 + ∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1))

theorem heightBudget_nonneg {a c : ℕ} (d : MStarData a) (hc : 2 ≤ c) :
    0 ≤ heightBudget d c := by
  have hC := Real.log_nonneg d.one_le_C₀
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

theorem residueHeightMeanBound_eq {a : ℕ} (d : MStarData a) (c : ℕ) :
    d.residueHeightMeanBound c = 1 + heightBudget d c := by
  unfold MStarData.residueHeightMeanBound heightBudget
  ring

/-- All parameters are fixed in L before the scale N varies. -/
def paperWindow (c r t : ℕ) (ε η : ℝ) (L N : ℕ) : Window where
  L := L
  L₀ := Parameter.padding (c ^ t) ε
  Δ := Parameter.buffer ε t r L
  w := resonanceSmallCutoff N
  z := ⌊(N : ℝ) ^ ((Parameter.level L : ℝ)⁻¹)⌋₊
  S := Parameter.window (c ^ t) η N
  cut := (N : ℝ) ^ Parameter.theta L

def mainTerm {c r : ℕ} (d : MStarData (c ^ r)) (t : ℕ) (ε : ℝ) (L : ℕ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-(1 + Parameter.delta ε) *
    Parameter.averagedHits (c ^ t) ε (supportDensity d.coeff) (heightBudget d c) t r L)

/-- Removing one global exceptional set costs its density exactly once. -/
theorem frequency_sub_exception_le (P Bad A : ℕ → Prop) (N : ℕ)
    (h : ∀ n, P n → ¬Bad n → A n) :
    dyadicFrequency P N - dyadicFrequency Bad N ≤ dyadicFrequency A N := by
  have hs : ∀ n, P n → A n ∨ Bad n := by
    intro n hn
    by_cases hb : Bad n
    · exact Or.inr hb
    · exact Or.inl (h n hn hb)
  have hm := dyadicFrequency_mono hs N
  have hu := dyadicFrequency_or_le A Bad N
  linarith

theorem le_lowerFrequency_of_approximations (P : ℕ → Prop) (b : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℕ in atTop, b - τ ≤ dyadicFrequency P N) :
    b ≤ lowerFrequency P := by
  apply (le_liminf_iff
    (isCoboundedUnder_ge_of_le atTop (dyadicFrequency_le_one P))
    (isBoundedUnder_of ⟨0, dyadicFrequency_nonneg P⟩)).2
  intro b' hb'
  have hτ : 0 < (b - b') / 2 := by linarith
  filter_upwards [h ((b - b') / 2) hτ] with N hN
  linarith

/-- This is only the deterministic/global transfer.  The two arithmetic
frequency bounds are distinct hypotheses about the same literal window. -/
theorem actual_event_lower_of_good_and_exception
    {c r t L : ℕ} (d : MStarData (c ^ r)) (hc : 2 ≤ c) (ht : 1 ≤ t)
    (f : ℕ → Window) (b e : ℝ)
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

#print axioms frequency_sub_exception_le
#print axioms actual_event_lower_of_good_and_exception

end LambertDigits.Resonance.Geometry
