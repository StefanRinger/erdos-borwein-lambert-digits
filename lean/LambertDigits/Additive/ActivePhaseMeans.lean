import LambertDigits.Additive.ActiveModulus
import LambertDigits.Additive.PhaseSourceMeans

/-! # Exact phase-cell means at the genuine active scales

The arithmetic scale goes to infinity with both residue cutoffs fixed.
Only the separate final density limit removes those cutoffs.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), eventually the
literal phase-compatible retained interval has positive length. -/
theorem phaseLengthPositiveEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    (C : ℝ) {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop, margin w C Y < wordLength w C g Y := by
  have hpos := (phaseLengthOverSquareTendsto hdiv C hg).eventually_const_lt
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hpos] with Y hY
  have hL : 0 < ((wordLength w C g Y - margin w C Y : ℕ) : ℝ) :=
    (div_pos_iff.mp hY).resolve_right (by
      intro h
      exact (not_lt_of_ge (sq_nonneg (activeScale w Y))) h.2)
      |>.1
  have hLn : 0 < wordLength w C g Y - margin w C Y := by exact_mod_cast hL
  exact Nat.sub_pos_iff_lt.mp hLn

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the margin is
negligible relative to the retained phase length, not only the full word. -/
theorem marginOverPhaseLengthTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ} (hg : 0 < g) :
    Tendsto (fun Y : ℝ => (margin w C Y : ℝ) /
      ((wordLength w C g Y - margin w C Y : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := (marginOverSquareTendsto hdiv hC).div
    (phaseLengthOverSquareTendsto hdiv C hg) (by norm_num : (1 : ℝ) ≠ 0)
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards [(activeScaleTendsto hdiv).eventually_gt_atTop 0] with Y hξ
  change (margin w C Y : ℝ) / activeScale w Y ^ 2 /
    (((wordLength w C g Y - margin w C Y : ℕ) : ℝ) / activeScale w Y ^ 2) = _
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hξ.ne')]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact
two-margin factor in the central source balance tends to one. -/
theorem centralBoundaryFactorTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ} (hg : 0 < g) :
    Tendsto (fun Y : ℝ =>
      (((wordLength w C g Y - margin w C Y) - margin w C Y : ℕ) : ℝ) /
        ((wordLength w C g Y - margin w C Y : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hratio := marginOverPhaseLengthTendsto hdiv hC hg
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [phaseLengthPositiveEventually hdiv C hg,
    hratio.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with Y hL hsmall
  have hL0 : (0 : ℝ) < ((wordLength w C g Y - margin w C Y : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hL
  have hm : margin w C Y ≤ wordLength w C g Y - margin w C Y := by
    have hh := (div_lt_one hL0).mp hsmall
    exact_mod_cast hh.le
  rw [Nat.cast_sub hm, sub_div, div_self hL0.ne']

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the original
class-averaged central incidence count per literal phase cell at the actual
active scale, with fixed residue cutoffs. -/
def centralPhaseIntensity (w : ℕ → ℕ) (C : ℝ) (g : ℕ) (η : ℝ)
    (P k : ℕ) (b : Fin g) (Y : ℝ) : ℝ :=
  periodicCentralIntensity w g P k (modulus w Y)
    (LambertDigits.Arithmetic.Model.dilations (dilation w Y) η)
    (margin w C Y) (wordLength w C g Y) b

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact
finite source-phase formula is eventually valid for the actual active Q,
all retained dilations, and the prescribed phase-compatible word length. -/
theorem centralPhaseIntensityEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    (C : ℝ) {g : ℕ} (hg : 0 < g) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (P k : ℕ) (b : Fin g) :
    ∀ᶠ Y : ℝ in atTop,
      centralPhaseIntensity w C g η P k b Y =
        (g : ℝ) * (((wordLength w C g Y - margin w C Y) - margin w C Y : ℕ) : ℝ) /
          ((wordLength w C g Y - margin w C Y : ℕ) : ℝ) *
          periodicPhaseDensity w g P k b := by
  filter_upwards [(activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1,
    phaseLengthPositiveEventually hdiv C hg,
    fixedPeriodDvdQuotient hdiv (LambertDigits.Binary.typeModulus g P k)
      (LambertDigits.Binary.typeModulus_pos hg P k)] with Y hξ hν hx hperiod
  unfold centralPhaseIntensity
  apply periodicCentralIntensityEq w P k (margin w C Y) (wordLength w C g Y)
    hg (modulusPos w Y) (LambertDigits.Arithmetic.Model.dilations (dilation w Y) η)
    (LambertDigits.Arithmetic.Model.dilations_nonempty (dilationPos w Y) hη0 hη1) hx
    (phaseLengthDivisible w C g Y)
  · intro d hd
    exact LambertDigits.Arithmetic.Model.dilations_pos hd
  · intro d hd
    have hdpos := LambertDigits.Arithmetic.Model.dilations_pos hd
    have hdD := LambertDigits.Arithmetic.Model.dilations_le hd
    exact smallIntegerDvdModulus hξ hν hdpos (by nlinarith)
  · intro d hd
    exact hperiod d (LambertDigits.Arithmetic.Model.dilations_pos hd) (LambertDigits.Arithmetic.Model.dilations_le hd)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), for every
fixed cutoff the literal central incidence intensity tends through all
real scales to g times its periodic source-image density. -/
theorem centralPhaseIntensityTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (P k : ℕ) (b : Fin g) :
    Tendsto (centralPhaseIntensity w C g η P k b) atTop
      (𝓝 ((g : ℝ) * periodicPhaseDensity w g P k b)) := by
  have h := ((centralBoundaryFactorTendsto hdiv hC hg).const_mul (g : ℝ)).mul_const
    (periodicPhaseDensity w g P k b)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [centralPhaseIntensityEventually hdiv C hg hη0 hη1 P k b] with Y hY
  rw [hY]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the two
successive limits of the actual central source balance: first every real
arithmetic scale, then the fixed cutoffs, giving the original intensity g·π_b.
This statement precedes the separate landing, deletion and tail losses. -/
theorem centralPhaseIntensityIteratedLimit {w : ℕ → ℕ} (hw : LambertDigits.Additive.Model.additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ} (hg : 0 < g)
    (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (b : Fin g) :
    (∀ P k : ℕ, Tendsto (centralPhaseIntensity w C g η P k b) atTop
      (𝓝 ((g : ℝ) * periodicPhaseDensity w g P k b))) ∧
    Tendsto (fun P : ℕ => (g : ℝ) * periodicPhaseDensity w g P (2 * P) b)
      atTop (𝓝 ((g : ℝ) * shiftResidueDensity w g b)) :=
  ⟨fun P k => centralPhaseIntensityTendsto hdiv hC hg hη0 hη1 P k b,
    periodicPhaseIntensityTendsto hw hg hs b⟩

end LambertDigits.Additive.Active

#print axioms LambertDigits.Additive.Active.phaseLengthPositiveEventually
#print axioms LambertDigits.Additive.Active.marginOverPhaseLengthTendsto
#print axioms LambertDigits.Additive.Active.centralBoundaryFactorTendsto
#print axioms LambertDigits.Additive.Active.centralPhaseIntensityEventually
#print axioms LambertDigits.Additive.Active.centralPhaseIntensityTendsto
#print axioms LambertDigits.Additive.Active.centralPhaseIntensityIteratedLimit
