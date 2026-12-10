import LambertDigits.Additive.ActiveIncidenceNormalization
import LambertDigits.Additive.ColoredPhaseField

/-! # Exact active phase-field sizes and normalization

The source offsets are the original common range, and the denominator is
the literal phase-cell count. In particular every estimate retains the
factor g caused by restricting to one target-height phase.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology

namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual restricted dilations, fixed before constructing the phase field. -/
def phaseWordSet (w : ℕ → ℕ) (η Y : ℝ) : Finset ℕ := dilations (dilation w Y) η

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full actual reading length, including the prescribed upper margin. -/
def phaseReadLength (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) : ℕ :=
  wordLength w C' g Y + margin w C' Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact common number of actual target cells in the selected phase. -/
def phaseFieldCellCount (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η Y : ℝ) : ℕ :=
  phaseCellCount (phaseWordSet w η Y) (margin w C' Y) (wordLength w C' g Y) g

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full actual incidence count before deletions. -/
def phaseIncidenceCount (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η Y : ℝ) : ℕ :=
  (phaseWordSet w η Y).card * phaseReadLength w C' g Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The positive retained interval has positive exact phase-cell count. -/
theorem phaseFieldCellCountPositive (w : ℕ → ℕ) (C' : ℝ) {g : ℕ} (hg : 0 < g)
    {η Y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hx : margin w C' Y < wordLength w C' g Y) :
    0 < phaseFieldCellCount w C' g η Y := by
  have hlen : 0 < wordLength w C' g Y - margin w C' Y := Nat.sub_pos_of_lt hx
  have hdiv := phaseLengthDivisible w C' g Y
  apply Nat.mul_pos
  · exact card_pos.mpr (dilations_nonempty (dilationPos w Y) hη hη1)
  · exact Nat.div_pos (Nat.le_of_dvd hlen hdiv) hg

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact phase-cell count is positive through all sufficiently large real scales. -/
theorem phaseFieldCellCountPositiveEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    (C' : ℝ) {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ Y : ℝ in atTop, 0 < phaseFieldCellCount w C' g η Y := by
  filter_upwards [phaseLengthPositiveEventually hdiv C' hg] with Y hx
  exact phaseFieldCellCountPositive w C' hg hη hη1 hx

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Multiplying the exact number of phase cells by g restores the full retained
cell count without rounding loss. -/
theorem phaseFieldCellCountMulPhase (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η Y : ℝ) :
    g * phaseFieldCellCount w C' g η Y =
      (phaseWordSet w η Y).card * (wordLength w C' g Y - margin w C' Y) := by
  unfold phaseFieldCellCount phaseCellCount
  rw [← Nat.mul_assoc, Nat.mul_comm g, Nat.mul_assoc,
    Nat.mul_div_cancel' (phaseLengthDivisible w C' g Y)]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual common offset count per phase cell is at most 6g/η whenever the
full reading length is at most twice the retained height length. -/
theorem phaseOffsetsPerCellLe (w : ℕ → ℕ) (C' : ℝ) {g : ℕ} (hg : 0 < g)
    {η Y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hx : margin w C' Y < wordLength w C' g Y)
    (hL : phaseReadLength w C' g Y ≤ 2 * (wordLength w C' g Y - margin w C' Y)) :
    ((offsets w C' g Y).card : ℝ) / phaseFieldCellCount w C' g η Y ≤
      6 * (g : ℝ) / η := by
  have hD : 1 ≤ dilation w Y := dilationPos w Y
  have hread : 1 ≤ phaseReadLength w C' g Y := by unfold phaseReadLength; omega
  have hk : (offsets w C' g Y).card ≤ 3 * dilation w Y * phaseReadLength w C' g Y := by
    have hmul := Nat.mul_le_mul_left (dilation w Y) hread
    simp only [offsets, card_range]
    change dilation w Y * (phaseReadLength w C' g Y + 1) + 1 ≤ _
    nlinarith
  have hk' : (offsets w C' g Y).card ≤
      6 * dilation w Y * (wordLength w C' g Y - margin w C' Y) := by
    exact hk.trans (by nlinarith [Nat.mul_le_mul_left (3 * dilation w Y) hL])
  have hcard := (card_dilations_bounds (dilation w Y) hη.le hη1).1
  have hlen : (0 : ℝ) ≤ ((wordLength w C' g Y - margin w C' Y : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hcard' := mul_le_mul_of_nonneg_right hcard hlen
  have hmul : (g : ℝ) * phaseFieldCellCount w C' g η Y =
      ((phaseWordSet w η Y).card : ℝ) *
        ((wordLength w C' g Y - margin w C' Y : ℕ) : ℝ) := by
    exact_mod_cast phaseFieldCellCountMulPhase w C' g η Y
  have hkR : ((offsets w C' g Y).card : ℝ) ≤
      6 * (dilation w Y : ℝ) * ((wordLength w C' g Y - margin w C' Y : ℕ) : ℝ) := by
    exact_mod_cast hk'
  have hscaled := mul_le_mul_of_nonneg_right hkR hη.le
  have hcount : η * (dilation w Y : ℝ) *
      ((wordLength w C' g Y - margin w C' Y : ℕ) : ℝ) ≤
        (g : ℝ) * phaseFieldCellCount w C' g η Y := by
    simpa only [phaseWordSet, hmul] using hcard'
  have hJ : (0 : ℝ) < phaseFieldCellCount w C' g η Y := by
    exact_mod_cast phaseFieldCellCountPositive w C' hg hη hη1 hx
  apply (div_le_iff₀ hJ).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hη).mpr
  nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true offset/cell ratio is uniformly controlled through all real scales. -/
theorem phaseOffsetsPerCellEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ Y : ℝ in atTop,
      ((offsets w C' g Y).card : ℝ) / phaseFieldCellCount w C' g η Y ≤
        6 * (g : ℝ) / η := by
  filter_upwards [phaseLengthPositiveEventually hdiv C' hg,
    readingLengthLeTwicePhaseEventually hdiv hC' hg] with Y hx hL
  exact phaseOffsetsPerCellLe w C' hg hη hη1 hx hL

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual incidence/cell ratio is eventually bounded by 2g. -/
theorem phaseIncidencesPerCellEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ Y : ℝ in atTop,
      (phaseIncidenceCount w C' g η Y : ℝ) / phaseFieldCellCount w C' g η Y ≤ 2 * g := by
  filter_upwards [phaseLengthPositiveEventually hdiv C' hg,
    readingLengthLeTwicePhaseEventually hdiv hC' hg] with Y hx hL
  have hJ : (0 : ℝ) < phaseFieldCellCount w C' g η Y := by
    exact_mod_cast phaseFieldCellCountPositive w C' hg hη hη1 hx
  apply (div_le_iff₀ hJ).mpr
  have hbound := Nat.mul_le_mul_left (phaseWordSet w η Y).card hL
  have hmul := phaseFieldCellCountMulPhase w C' g η Y
  have hnat : phaseIncidenceCount w C' g η Y ≤ 2 * g * phaseFieldCellCount w C' g η Y := by
    unfold phaseIncidenceCount phaseReadLength
    nlinarith
  exact_mod_cast hnat

end LambertDigits.Additive.Active
