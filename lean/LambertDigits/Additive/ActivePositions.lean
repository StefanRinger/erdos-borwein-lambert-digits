import LambertDigits.Additive.WordPositions
import LambertDigits.Additive.ActiveRemainderBounds
import LambertDigits.Additive.ActivePhaseMeans

/-! # The real active position error and restricted-dilation transfer -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), each fixed
power of the true active reciprocal mass is negligible against output scale. -/
theorem activePowerDivOutputTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (k : ℕ) :
    Tendsto (fun Y : ℝ => activeScale w Y ^ k / Y) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun Y : ℝ => 1/activeScale w Y)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (pow_nonneg (activeScaleNonneg w Y) _) hY.le
  · filter_upwards [activePowerLeOutput hdiv (k+1),
      (activeScaleTendsto hdiv).eventually_gt_atTop 0,eventually_gt_atTop (0 : ℝ)]
      with Y hp hξ hY
    have hb : activeScale w Y ^ k ≤ Y/activeScale w Y :=
      (le_div_iff₀ hξ).mpr (by simpa only [pow_succ] using hp)
    have hd := div_le_div_of_nonneg_right hb hY.le
    have he : (Y/activeScale w Y)/Y = 1/activeScale w Y := by field_simp
    exact hd.trans_eq he
  · exact (activeScaleTendsto hdiv).const_div_atTop 1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact
saturated modulus is negligible compared with the actual sample N=DY. -/
theorem modulusDivSampleTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (fun Y : ℝ => (modulus w Y : ℝ)/sampleScale w Y) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun Y : ℝ => 1/Real.sqrt (sampleScale w Y))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (Nat.cast_nonneg _) (sampleScalePos hY).le
  · filter_upwards [modulusPowerBound hdiv (1/2) (by norm_num),
      eventually_gt_atTop (0 : ℝ)] with Y hQ hY
    have hN := sampleScalePos (w := w) hY
    have hs : 0 < Real.sqrt (sampleScale w Y) := Real.sqrt_pos.mpr hN
    have hQ' : (modulus w Y : ℝ) ≤ Real.sqrt (sampleScale w Y) := by
      simpa only [Real.sqrt_eq_rpow] using hQ
    have he : Real.sqrt (sampleScale w Y)/sampleScale w Y =
        1/Real.sqrt (sampleScale w Y) := by
      apply (div_eq_div_iff hN.ne' hs.ne').mpr
      simpa only [one_mul,pow_two] using Real.sq_sqrt hN.le
    exact (div_le_div_of_nonneg_right hQ' hN.le).trans_eq he
  · exact (Real.tendsto_sqrt_atTop.comp (sampleScaleTendsto hdiv)).const_div_atTop 1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal
phase-compatible word remains negligible at the actual output scale. -/
theorem wordLengthDivOutputTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    Tendsto (fun Y : ℝ => (wordLength w C' g Y : ℝ)/Y) atTop (𝓝 0) := by
  have h := (wordLengthOverSquareTendsto hdiv hC' hg).mul (activePowerDivOutputTendsto hdiv 2)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [(activeScaleTendsto hdiv).eventually_gt_atTop 0] with Y hξ
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the complete
position error with actual N, Q, D and the phase-compatible word length. -/
def positionError (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) : ℝ :=
  4*((modulus w Y : ℝ)+dilation w Y)/sampleScale w Y +
    2*(wordLength w C' g Y : ℝ)/Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the complete
position error vanishes through every real output scale. -/
theorem positionErrorTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    Tendsto (positionError w C' g) atTop (𝓝 0) := by
  have h := ((modulusDivSampleTendsto hdiv).add
    (tendsto_id.const_div_atTop (1 : ℝ))).const_mul 4
  have h' := h.add ((wordLengthDivOutputTendsto hdiv hC' hg).const_mul 2)
  simp only [add_zero,mul_zero] at h'
  apply h'.congr
  intro Y
  have hD : (dilation w Y : ℝ) ≠ 0 := by exact_mod_cast (dilationPos w Y).ne'
  unfold positionError sampleScale
  simp only [id_eq]
  field_simp
  <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
restricted word average at the active scale. -/
def outputWordMean (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η Y : ℝ) (a : ℕ → ℝ) : ℝ :=
  sampleRestrictedWordMean a (dilation w Y) (modulus w Y)
    (margin w C' Y) (wordLength w C' g Y) η Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
restricted active word lower bound is transferred to every real dyadic
output scale, uniformly over all bounded tests and all restricted means. -/
theorem outputWordMeanUpperDyadic {w : ℕ → ℕ} {C' : ℝ} {g : ℕ}
    {Y η : ℝ} (hY : 0 < Y) (hη : 0 < η) (hη1 : η ≤ 1)
    (hx : margin w C' Y < wordLength w C' g Y)
    (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) :
    outputWordMean w C' g η Y a ≤ dyadicMean a Y + 4*η + 3/Y + positionError w C' g Y :=
  sampleRestrictedWordUpperDyadic a ha0 ha1 (dilationPos w Y) (modulusPos w Y) hY hη hη1 hx

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the last
scale threshold is uniform in the actual bounded output test. -/
theorem outputWordMeanUpperEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → (∀ n, a n ≤ 1) →
      outputWordMean w C' g η Y a ≤ dyadicMean a Y + 4*η + ε := by
  have hr := (tendsto_id.const_div_atTop (3 : ℝ)).add (positionErrorTendsto hdiv hC' hg)
  simp only [add_zero] at hr
  filter_upwards [eventually_gt_atTop (0 : ℝ),phaseLengthPositiveEventually hdiv C' hg,
    hr.eventually (ge_mem_nhds hε)] with Y hY hx he η hη hη1 a ha0 ha1
  have h := outputWordMeanUpperDyadic hY hη hη1 hx a ha0 ha1
  simp only [id_eq] at he
  linarith

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.positionErrorTendsto
#print axioms LambertDigits.Additive.Active.outputWordMeanUpperEventually
