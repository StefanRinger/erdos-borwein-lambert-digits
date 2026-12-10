import LambertDigits.Additive.ColoredCollisionSample
import LambertDigits.Additive.ActivePositions
import LambertDigits.Additive.ActivePhaseFieldParameters

/-! # Literal active collision windows inside a cumulative source increment -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model LambertDigits.Additive.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a fixed geometric outer source endpoint for the actual restricted word family. -/
def collisionOuterScale (η Y : ℝ) : ℝ := 2*Y/(1-2*η)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact literal ordered-pair increment on the real source interval. -/
def collisionIncrement (w : ℕ → ℕ) (η Y : ℝ) : ℝ :=
  cumulativeOrderedPairs w (collisionOuterScale η Y)-cumulativeOrderedPairs w Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine reading length plus its floor boundary is negligible relative to output scale. -/
theorem readingLengthPlusOneDivOutputTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    Tendsto (fun Y : ℝ => ((phaseReadLength w C' g Y : ℝ)+1)/Y) atTop (𝓝 0) := by
  have h := (readingLengthOverSquareTendsto hdiv hC' hg).mul (activePowerDivOutputTendsto hdiv 2)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [(activeScaleTendsto hdiv).eventually_gt_atTop 0] with Y hξ
  unfold phaseReadLength
  push_cast
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact geometric slack absorbs the entire true reading length and the one ceiling boundary. -/
theorem collisionOuterSlack {η Y : ℝ} (hY : 0 ≤ Y) (hη0 : 0 ≤ η) (hη : η < 1/2) :
    2*(Y/(1-η))+η*Y ≤ collisionOuterScale η Y := by
  have hden : 0 < 1-η := by linarith
  have hden2 : 0 < 1-2*η := by linarith
  have hU : 0 ≤ Y/(1-η) := div_nonneg hY hden.le
  have hYU : Y ≤ Y/(1-η) := (le_div_iff₀ hden).mpr (by nlinarith [mul_nonneg hη0 hY])
  have hcoef : 2+η ≤ 2*(1-η)/(1-2*η) := by
    apply (le_div_iff₀ hden2).mpr
    nlinarith [sq_nonneg η]
  calc
    _ ≤ (2+η)*(Y/(1-η)) := by nlinarith [mul_le_mul_of_nonneg_left hYU hη0]
    _ ≤ (2*(1-η)/(1-2*η))*(Y/(1-η)) := mul_le_mul_of_nonneg_right hcoef hU
    _ = _ := by unfold collisionOuterScale; field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every genuine read window is contained in the actual cumulative source interval. -/
theorem collisionSourceWindowBounds {w : ℕ → ℕ} {C' η Y : ℝ} {g : ℕ}
    (hY : 0 < Y) (hη0 : 0 ≤ η) (hη : η < 1/2)
    (hL : (phaseReadLength w C' g Y : ℝ)+1 ≤ η*Y)
    {d n : ℕ} (hd : d ∈ phaseWordSet w η Y) (hn : n ∈ sample (sampleScale w Y)) :
    ⌊Y⌋₊ ≤ coverIndex d n ∧
      coverIndex d n+phaseReadLength w C' g Y ≤ ⌊collisionOuterScale η Y⌋₊ := by
  have hdpos := dilations_pos hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hden : 0 < 1-η := by linarith
  have hden2 : 0 < 1-2*η := by linarith
  have hdD : (d : ℝ) ≤ dilation w Y := by exact_mod_cast dilations_le hd
  have hnear := dilations_restricted hd
  have hlo : Y ≤ sampleScale w Y/d := by
    apply (le_div_iff₀ hdR).mpr
    simpa only [sampleScale,mul_comm] using mul_le_mul_of_nonneg_left hdD hY.le
  have hhi : sampleScale w Y/d ≤ Y/(1-η) := by
    apply (div_le_div_iff₀ hdR hden).mpr
    have h := mul_le_mul_of_nonneg_left hnear.le hY.le
    dsimp only [sampleScale]
    nlinarith
  have hb := cover_index_source_bounds (sampleScalePos (w := w) hY).le hdpos hn
  refine ⟨(Nat.floor_mono hlo).trans hb.1,?_⟩
  have hceil : (coverIndex d n : ℝ) ≤ 2*(sampleScale w Y/d)+1 := by
    have hbc : (coverIndex d n : ℝ) ≤ (⌊2*(sampleScale w Y/d)⌋₊ : ℝ)+1 := by exact_mod_cast hb.2
    exact hbc.trans (by linarith [Nat.floor_le (show 0 ≤ 2*(sampleScale w Y/d) from mul_nonneg (by norm_num) (div_nonneg (sampleScalePos hY).le hdR.le))])
  apply (Nat.le_floor_iff (show 0 ≤ collisionOuterScale η Y by unfold collisionOuterScale; positivity)).mpr
  rw [Nat.cast_add]
  calc
    _ ≤ 2*(Y/(1-η))+η*Y := by linarith
    _ ≤ _ := collisionOuterSlack hY.le hη0 hη

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal source-window containment holds eventually for all true sampled sources and all retained dilations. -/
theorem collisionSourceWindowBoundsEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη0 : 0 < η) (hη : η < 1/2) :
    ∀ᶠ Y : ℝ in atTop, ∀ d ∈ phaseWordSet w η Y, ∀ n ∈ sample (sampleScale w Y),
      ⌊Y⌋₊ ≤ coverIndex d n ∧
        coverIndex d n+phaseReadLength w C' g Y ≤ ⌊collisionOuterScale η Y⌋₊ := by
  filter_upwards [(readingLengthPlusOneDivOutputTendsto hdiv hC' hg).eventually (ge_mem_nhds hη0),
    eventually_gt_atTop (0 : ℝ)] with Y hL hY
  intro d hd n hn
  exact collisionSourceWindowBounds hY hη0.le hη ((div_le_iff₀ hY).mp hL) hd hn

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), true active AP collisions transfer directly to the genuine cumulative G_w increment, without a new analytic boundary argument. -/
theorem activeSourcePairSampleLeIncrement {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    (v : ℕ → ℕ) {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη0 : 0 < η) (hη : η < 1/2) :
    ∀ᶠ Y : ℝ in atTop,
      samplesMean (sampleScale w Y) (modulus w Y) (fun n =>
        ∑ d ∈ phaseWordSet w η Y,
          ((orderedSourcePairs v (Ioc (coverIndex d n) (coverIndex d n+phaseReadLength w C' g Y))).card : ℝ)) ≤
        ((phaseWordSet w η Y).card : ℝ)*phaseReadLength w C' g Y*
          (1+4*modulus w Y/sampleScale w Y)/Y*collisionIncrement v η Y := by
  filter_upwards [collisionSourceWindowBoundsEventually hdiv hC' hg hη0 hη,sourceModulusSmall hdiv,
    eventually_gt_atTop (0 : ℝ)] with Y hwindow hN hY
  have hden : 0 < 1-2*η := by linarith
  have hYup : Y ≤ collisionOuterScale η Y := by
    unfold collisionOuterScale
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_nonneg hη0.le hY.le]
  have h := sampleSourcePairSumLePrefixIncrement v (modulusPos w Y) hN
    (phaseWordSet w η Y) (phaseReadLength w C' g Y) ⌊Y⌋₊ ⌊collisionOuterScale η Y⌋₊
    (Nat.floor_mono hYup) (fun _ hd => dilations_pos hd) (fun _ hd => dilations_le hd) hwindow
  refine h.trans_eq ?_
  have hD : (dilation w Y : ℝ) ≠ 0 := by exact_mod_cast (dilationPos w Y).ne'
  unfold collisionIncrement cumulativeOrderedPairs sampleScale
  field_simp

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.collisionSourceWindowBoundsEventually
#print axioms LambertDigits.Additive.Active.activeSourcePairSampleLeIncrement
