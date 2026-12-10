import LambertDigits.Additive.ActiveColoredField

/-! # Exact active source coverage and the full positive phase mean -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every actual positive source incidence belongs to the unchanged common
active offset range, uniformly in its original initial class. -/
theorem phaseSourceOffsetCoverage (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η Y : ℝ)
    (a : ℕ) :
    ∀ dj ∈ incidences (phaseWordSet w η Y) (phaseReadLength w C' g Y),
      sourceShift dj.1 a dj.2 ∈ offsets w C' g Y := by
  intro dj hdj
  rcases mem_product.mp hdj with ⟨hd, hj⟩
  apply mem_range.mpr
  have ht := source_shift_lt (dilations_pos hd) (dilations_le hd)
    (mem_Icc.mp hj).2 a
  exact ht.trans_le (Nat.le_succ _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every prime divisor of the actual saturated modulus is a small prime. -/
theorem modulusPrimeBound (w : ℕ → ℕ) (Y : ℝ) (p : ℕ)
    (hp : p.Prime) (hdvd : p ∣ modulus w Y) : p ≤ primeCutoff w Y := by
  by_contra hle
  exact (hp.coprime_iff_not_dvd.mp (primeCoprimeModulus hp (Nat.lt_of_not_ge hle))) hdvd

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual finite window is eventually nonempty, so its original upper
endpoint exceeds the actual rounded small-prime cutoff. -/
theorem primeWindowOrderedEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    ∀ᶠ Y : ℝ in atTop, (primeCutoff w Y : ℝ) ≤ windowUpper w Y := by
  filter_upwards [(activeWindowTendsto hdiv).eventually_gt_atTop 0,
    eventually_ge_atTop (0 : ℝ)] with Y hmass hY
  have hne : (primeWindow w Y).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have hzero : windowMass w Y = 0 := by simp only [windowMass, he, sum_empty]
    linarith
  obtain ⟨p, hp⟩ := hne
  have hmem := (memPrimeWindow hY p).mp hp
  exact (show (primeCutoff w Y : ℝ) ≤ (p : ℝ) by exact_mod_cast hmem.2.1.le).trans hmem.2.2.1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact full positive periodic phase source mean per original phase cell. -/
def fullPhaseIntensity (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η : ℝ)
    (P k : ℕ) (b : Fin g) (Y : ℝ) : ℝ :=
  ((phaseIncidenceCount w C' g η Y : ℝ) * periodicPhaseDensity w g P k b) /
    (phaseFieldCellCount w C' g η Y : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full positive source mean has the exact visible two-margin factor. -/
theorem fullPhaseIntensityEq (w : ℕ → ℕ) (C' : ℝ) {g : ℕ} (hg : 0 < g)
    {η Y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (P k : ℕ) (b : Fin g)
    (hx : margin w C' Y < wordLength w C' g Y) :
    fullPhaseIntensity w C' g η P k b Y =
      (g : ℝ) * (1 + 2 * ((margin w C' Y : ℝ) /
        ((wordLength w C' g Y - margin w C' Y : ℕ) : ℝ))) *
        periodicPhaseDensity w g P k b := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hds : (0 : ℝ) < (phaseWordSet w η Y).card := by
    exact_mod_cast card_pos.mpr (dilations_nonempty (dilationPos w Y) hη hη1)
  have hlen : (0 : ℝ) < ((wordLength w C' g Y - margin w C' Y : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hx
  have hw : (wordLength w C' g Y : ℝ) =
      ((wordLength w C' g Y - margin w C' Y : ℕ) : ℝ) + (margin w C' Y : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hx.le).symm
  simp only [fullPhaseIntensity, phaseIncidenceCount, phaseFieldCellCount, phaseCellCount,
    phaseReadLength, Nat.cast_mul, Nat.cast_add]
  rw [Nat.cast_div (phaseLengthDivisible w C' g Y) hgR.ne', hw]
  field_simp <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
At every fixed cutoff the actual full positive phase source mean converges
through all real scales to g times its periodic source density. -/
theorem fullPhaseIntensityTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (P k : ℕ) (b : Fin g) :
    Tendsto (fullPhaseIntensity w C' g η P k b) atTop
      (𝓝 ((g : ℝ) * periodicPhaseDensity w g P k b)) := by
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).add ((marginOverPhaseLengthTendsto hdiv hC' hg).const_mul 2)).const_mul
    (g : ℝ)).mul_const (periodicPhaseDensity w g P k b)
  simp only [mul_zero, add_zero, mul_one] at h
  apply h.congr'
  filter_upwards [phaseLengthPositiveEventually hdiv C' hg] with Y hx
  exact (fullPhaseIntensityEq w C' hg hη hη1 P k b hx).symm

end LambertDigits.Additive.Active
