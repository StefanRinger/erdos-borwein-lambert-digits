import LambertDigits.Additive.GroupedPatternOutput

/-! # Vanishing original exterior and position costs for grouped patterns -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.GroupedTame
open PaperParameter PaperArray

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
genuine grouped normalization preserves the vanishing original exterior error. -/
theorem exteriorCostTendsto (F : Finset ℕ) {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀p v : ℕ,p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4) :
    Tendsto (fun Y : ℝ => (((ell Y-TameParameters.x0 C Y : ℕ) : ℝ)/
      patternBlocks F (TameParameters.x0 C Y) (ell Y))*TameModel.outsideMean f C Y η)
      atTop (𝓝 0) := by
  simpa only [mul_zero] using (interiorOverBlocksTendsto F C).mul
    (TameModel.outside_mean_tendsto hf.additive C hC1 hC hη hη4)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), actual
grouped inner emptiness transfers to original arithmetic patterns with a vanishing exterior cost. -/
theorem innerVoidLeOutputEventually (F : Finset ℕ) {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀p v : ℕ,p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠY : ℝ in atTop,innerVoidSampleMean F f C Y η ≤
      outputSampleMean F C Y η (patternVoidIndicator f F)+ε := by
  filter_upwards [TameParameters.eventually_x0_lt_ell C,blocksPositiveEventually F C,
    (exteriorCostTendsto F hf C hC1 hC hη hη4).eventually (ge_mem_nhds hε)]
    with Y hx hb he
  exact (innerVoidSampleLeOutput F f C hη (by linarith) hx hb).trans (add_le_add le_rfl he)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual grouped starting positions retain only the original AP and word endpoint errors. -/
def outputPositionError (Y : ℝ) : ℝ :=
  3/Y+4*((Q Y : ℝ)+D Y)/N Y+2*(ell Y : ℝ)/Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
unchanged original grouped-position error vanishes on all real scales. -/
theorem outputPositionErrorTendsto : Tendsto outputPositionError atTop (𝓝 0) := by
  have hi : Tendsto (fun Y : ℝ => 3/Y) atTop (𝓝 0) := tendsto_id.const_div_atTop 3
  have h := (hi.add position_error_tendsto).add (ell_div_Y_tendsto.const_mul 2)
  change Tendsto (fun Y => 3/Y+4*((Q Y : ℝ)+D Y)/N Y+2*(ell Y : ℝ)/Y) atTop (𝓝 0)
  simpa only [zero_add,mul_zero,mul_div_assoc] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual original grouped AP output test has its true dyadic output upper bound,
uniformly in every retained dilation width and every bounded test. -/
theorem outputSampleUpperEventually (F : Finset ℕ) (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠY : ℝ in atTop,∀η : ℝ,0 < η → η ≤ 1 → ∀test : ℕ → ℝ,
      (∀n,0 ≤ test n) → (∀n,test n ≤ 1) →
      outputSampleMean F C Y η test ≤ dyadicMean test Y+4*η+ε := by
  filter_upwards [TameParameters.eventually_x0_lt_ell C,blocksPositiveEventually F C,
    eventually_gt_atTop (0 : ℝ),outputPositionErrorTendsto.eventually (ge_mem_nhds hε)]
    with Y hx hb hY he η hη hη1 test ht0 ht1
  have h := groupedSampleOutputUpperDyadic test ht0 ht1 F
    (D_pos Y) (Q_pos Y) hY hη hη1 hx.le hb
  change outputSampleMean F C Y η test ≤ _ at h
  have he' : 3/Y+(4*((Q Y : ℝ)+D Y)/((D Y : ℝ)*Y)+2*(ell Y : ℝ)/Y) ≤ ε := by
    simpa only [outputPositionError,N,add_assoc] using he
  linarith

end LambertDigits.Additive.GroupedTame
