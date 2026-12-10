import LambertDigits.Additive.ActiveCollisionRates
import LambertDigits.Additive.Model.TamePairRatesDefinitions

/-! # The real active boundary and dilation rates for upper collision transfer -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all literal restricted active dilation source scales stay in the real dyadic window. -/
theorem activeDilationSourceBounds {w : ℕ → ℕ} {η Y : ℝ} (hY : 0 ≤ Y) (hη : η ≤ 1/2)
    {d : ℕ} (hd : d ∈ phaseWordSet w η Y) :
    Y ≤ sampleScale w Y/d ∧ sampleScale w Y/d ≤ 2*Y := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast dilations_pos hd
  have hdD : (d : ℝ) ≤ dilation w Y := by exact_mod_cast dilations_le hd
  have hnear := dilations_restricted hd
  have hηD := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (dilation w Y))
  have hhalf : (dilation w Y : ℝ) ≤ 2*d := by nlinarith
  constructor
  · apply (le_div_iff₀ hdpos).mpr
    have hm := mul_le_mul_of_nonneg_right hdD hY
    dsimp only [sampleScale]
    nlinarith
  · apply (div_le_iff₀ hdpos).mpr
    have hm := mul_le_mul_of_nonneg_right hhalf hY
    dsimp only [sampleScale]
    nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine active word family is nonempty at every scale for a positive restricted-dilation width. -/
theorem phaseWordSetCardPositive (w : ℕ → ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (Y : ℝ) :
    0 < (phaseWordSet w η Y).card :=
  card_pos.mpr (dilations_nonempty (dilationPos w Y) hη hη1)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the unchanged active read length satisfies the standard logarithmic majorant used by the existing free source-boundary lemma. -/
theorem activeReadLengthLogBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop, ((phaseReadLength w C' g Y+1 : ℕ) : ℝ) ≤ 8*Real.log Y^2 := by
  filter_upwards [activeScaleUpper w,(readingLengthOverSquareTendsto hdiv hC' hg).eventually
    (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    (activeScaleTendsto hdiv).eventually_gt_atTop 0,eventually_gt_atTop (1 : ℝ)]
    with Y hupper hlen hξ hY
  have hlog0 : 0 ≤ Real.log Y := (Real.log_pos hY).le
  have hξlog : activeScale w Y ≤ 2*Real.log Y := by
    have hh := Real.log_le_self (Real.log_pos hY).le
    linarith
  have hlen' : ((phaseReadLength w C' g Y+1 : ℕ) : ℝ) ≤ 2*activeScale w Y^2 := by
    exact (div_le_iff₀ (pow_pos hξ 2)).mp hlen
  have hsq := pow_le_pow_left₀ hξ.le hξlog 2
  nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual tame-source boundary is uniformly bounded on the full real active dilation window by the already proved vanishing logarithmic majorant. -/
theorem activeCollisionBoundaryUniform {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ)
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, Y ≤ u → u ≤ 2*Y →
      TameModel.collisionBoundary_f C u (phaseReadLength w C' g Y) ≤
        (4*(C : ℝ))*PaperArray.collisionBoundaryMajorant Y := by
  filter_upwards [activeReadLengthLogBound hdiv hC' hg,
    (readingLengthPlusOneDivOutputTendsto hdiv hC' hg).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),eventually_ge_atTop (5 : ℝ)] with Y hread hsmall hY u hlo hhi
  have hY0 : 0 < Y := by linarith
  have hL : (phaseReadLength w C' g Y : ℝ)+1 ≤ Y := by
    simpa only [one_mul] using (div_le_iff₀ hY0).mp hsmall
  have hlog5 : log (5 : ℝ) ≤ log Y := log_le_log (by norm_num) hY
  have hlogprod : log (5*Y) ≤ 2*log Y := by
    rw [log_mul (by norm_num : (5 : ℝ) ≠ 0) hY0.ne']
    linarith
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlogb : logb 2 (5*Y) ≤ 2*log Y/log 2 := div_le_div_of_nonneg_right hlogprod hlog2.le
  have hlogb0 : 0 ≤ logb 2 (5*Y) := logb_nonneg (by norm_num) (by linarith)
  have hb : PaperArray.collisionBoundary u (phaseReadLength w C' g Y) ≤
      4*PaperArray.collisionBoundaryMajorant Y := by
    calc
      _ ≤ ((phaseReadLength w C' g Y+1 : ℕ) : ℝ)*logb 2 (5*Y)/Y :=
        PaperArray.collisionBoundary_le_uniform (by linarith) hlo hhi hL
      _ ≤ (8*log Y^2)*(2*log Y/log 2)/Y :=
        div_le_div_of_nonneg_right (mul_le_mul hread hlogb hlogb0 (by positivity)) hY0.le
      _ = _ := by unfold PaperArray.collisionBoundaryMajorant; ring
  exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg C)).trans_eq (by ring)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal tame collision boundary averaged over the actual active word family. -/
def collisionBoundaryUpperMean (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (η Y : ℝ) : ℝ :=
  (∑ d ∈ phaseWordSet w η Y,
    TameModel.collisionBoundary_f C (sampleScale w Y/d) (phaseReadLength w C' g Y))/
    ((phaseWordSet w η Y).card : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine active boundary mean tends to zero through all real scales. -/
theorem collisionBoundaryUpperMeanTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ)
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) :
    Tendsto (collisionBoundaryUpperMean w C C' g η) atTop (𝓝 0) := by
  have hlim := PaperArray.collisionBoundaryMajorant_tendsto.const_mul (4*(C : ℝ))
  simp only [mul_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
    unfold collisionBoundaryUpperMean
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro d hd
    unfold TameModel.collisionBoundary_f
    exact mul_nonneg (Nat.cast_nonneg _) (PaperArray.collisionBoundary_nonneg
      ((activeDilationSourceBounds hY hηhalf hd).1.trans' hY) _)
  · filter_upwards [activeCollisionBoundaryUniform hdiv C hC' hg,eventually_ge_atTop (0 : ℝ)] with Y hb hY
    have hM : (0 : ℝ) < (phaseWordSet w η Y).card := by
      exact_mod_cast phaseWordSetCardPositive w hη (by linarith) Y
    unfold collisionBoundaryUpperMean
    apply (div_le_iff₀ hM).mpr
    calc
      _ ≤ ∑ _d ∈ phaseWordSet w η Y, (4*(C : ℝ))*PaperArray.collisionBoundaryMajorant Y := by
        apply sum_le_sum
        intro d hd
        exact hb _ (activeDilationSourceBounds hY hηhalf hd).1 (activeDilationSourceBounds hY hηhalf hd).2
      _ = _ := by simp; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual active dilation average of the original source collision statistic. -/
def activeDilationCollisionMean (w f : ℕ → ℕ) (η Y : ℝ) : ℝ :=
  (∑ d ∈ phaseWordSet w η Y, C_f f (sampleScale w Y/d))/((phaseWordSet w η Y).card : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), an all-real-scale source collision limit passes to the literal moving active dilation family, without replacing the source distribution. -/
theorem activeDilationCollisionMeanTendsto (w : ℕ → ℕ) {f : ℕ → ℕ} {κ : ℝ}
    (hlimit : Tendsto (C_f f) atTop (𝓝 κ)) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) :
    Tendsto (activeDilationCollisionMean w f η) atTop (𝓝 κ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨U,hU⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlimit) (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (0 : ℝ)] with Y hUle hY
  have hM : (0 : ℝ) < (phaseWordSet w η Y).card := by
    exact_mod_cast phaseWordSetCardPositive w hη (by linarith) Y
  have he : activeDilationCollisionMean w f η Y-κ =
      (∑ d ∈ phaseWordSet w η Y, (C_f f (sampleScale w Y/d)-κ))/((phaseWordSet w η Y).card : ℝ) := by
    unfold activeDilationCollisionMean
    rw [sum_sub_distrib]
    simp only [sum_const,nsmul_eq_mul]
    field_simp
  have hbound : |activeDilationCollisionMean w f η Y-κ| ≤ ε/2 := by
    rw [he,abs_div,abs_of_pos hM]
    apply (div_le_iff₀ hM).mpr
    calc
      _ ≤ ∑ d ∈ phaseWordSet w η Y, |C_f f (sampleScale w Y/d)-κ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ phaseWordSet w η Y, ε/2 := by
        apply sum_le_sum
        intro d hd
        simpa only [Real.dist_eq] using (hU _ (hUle.trans (activeDilationSourceBounds hY hηhalf hd).1)).le
      _ = _ := by simp; ring
  simpa only [Real.dist_eq] using hbound.trans_lt (half_lt_self hε)

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.collisionBoundaryUpperMeanTendsto
#print axioms LambertDigits.Additive.Active.activeDilationCollisionMeanTendsto
