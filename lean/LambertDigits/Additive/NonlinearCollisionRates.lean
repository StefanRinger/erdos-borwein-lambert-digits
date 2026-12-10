import LambertDigits.Additive.NonlinearCollisionBoundary
import LambertDigits.Additive.PowerCollisionLimit

/-! # Exact moving dilation averages for nonlinear source collisions -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), all actual
restricted source scales lie in the original real window [Y,2Y]. -/
theorem dilationSourceBounds {η Y : ℝ} (hY : 0≤Y) (hη : η≤1/2)
    {d : ℕ} (hd : d∈words η Y) :
    Y≤PaperParameter.N Y/d ∧ PaperParameter.N Y/d≤2*Y := by
  have hdpos : (0 : ℝ)<d := by exact_mod_cast dilations_pos hd
  have hdD : (d : ℝ)≤PaperParameter.D Y := by exact_mod_cast dilations_le hd
  have hnear := dilations_restricted hd
  have hηD := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (PaperParameter.D Y) : (0 : ℝ)≤_)
  have hhalf : (PaperParameter.D Y : ℝ)≤2*d := by nlinarith
  constructor
  · apply (le_div_iff₀ hdpos).mpr
    have hm := mul_le_mul_of_nonneg_right hdD hY
    dsimp only [PaperParameter.N]
    nlinarith
  · apply (div_le_iff₀ hdpos).mpr
    have hm := mul_le_mul_of_nonneg_right hhalf hY
    dsimp only [PaperParameter.N]
    nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
restricted word family is nonempty before taking any normalized average. -/
theorem wordsCardPositive {η : ℝ} (hη : 0<η) (hη1 : η≤1) (Y : ℝ) :
    0<(words η Y).card :=
  card_pos.mpr (dilations_nonempty (PaperParameter.D_pos Y) hη hη1)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
source collision average over the unchanged restricted dilation family. -/
def dilationCollisionMean (f : ℕ → ℕ) (η Y : ℝ) : ℝ :=
  (∑d∈words η Y,C_f f (PaperParameter.N Y/d))/((words η Y).card : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), any actual
all-real source collision limit survives the moving restricted dilation average. -/
theorem dilationCollisionMeanTendsto {f : ℕ → ℕ} {κ : ℝ}
    (hlimit : Tendsto (C_f f) atTop (𝓝 κ)) {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2) :
    Tendsto (dilationCollisionMean f η) atTop (𝓝 κ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨U,hU⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlimit) (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (0 : ℝ)] with Y hUle hY
  have hM : (0 : ℝ)<(words η Y).card := by
    exact_mod_cast wordsCardPositive hη (by linarith) Y
  have he : dilationCollisionMean f η Y-κ=
      (∑d∈words η Y,(C_f f (PaperParameter.N Y/d)-κ))/((words η Y).card : ℝ) := by
    unfold dilationCollisionMean
    rw [sum_sub_distrib]
    simp only [sum_const,nsmul_eq_mul]
    field_simp
  have hbound : |dilationCollisionMean f η Y-κ|≤ε/2 := by
    rw [he,abs_div,abs_of_pos hM]
    apply (div_le_iff₀ hM).mpr
    calc
      _ ≤ ∑d∈words η Y,|C_f f (PaperParameter.N Y/d)-κ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑_d∈words η Y,ε/2 := by
        apply sum_le_sum
        intro d hd
        simpa only [Real.dist_eq] using
          (hU _ (hUle.trans (dilationSourceBounds hY hηhalf hd).1)).le
      _ = _ := by simp; ring
  simpa only [Real.dist_eq] using hbound.trans_lt (half_lt_self hε)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the real
nonlinear source law gives the exact collision mean needed by the field. -/
theorem powerDilationCollisionMeanTendsto (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2) :
    Tendsto (dilationCollisionMean (powerOmegaShift alpha) η) atTop (𝓝 (1/2 : ℝ)) :=
  dilationCollisionMeanTendsto (powerCollisionTendsto hAS ha ha3) hη hηhalf

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
bounded source endpoint error averaged over all restricted dilations. -/
def collisionBoundaryMean (alpha η Y : ℝ) : ℝ :=
  (∑d∈words η Y,boundedSourceCollisionBoundary
    (powerSourceDisplacementCap alpha (3*Y)) (PaperParameter.N Y/d) (readLength alpha Y))/
      ((words η Y).card : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
extended read length is eventually at most the original output scale. -/
theorem readLengthLeOutputEventually {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    ∀ᶠ Y : ℝ in atTop,(readLength alpha Y : ℝ)+1≤Y := by
  filter_upwards [(readLengthOverSqrtTendsto ha ha3).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ)<1)),eventually_ge_atTop (1 : ℝ)]
    with Y hsmall hY
  have hs : 0<sqrt Y := sqrt_pos.mpr (by linarith)
  have hL := (div_le_iff₀ hs).mp hsmall
  have hsY := sqrt_le_self_iff.mpr (Or.inr hY)
  push_cast at hL
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the original
boundary average tends to zero; no artificial source distribution is inserted. -/
theorem collisionBoundaryMeanTendsto {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3)
    {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2) :
    Tendsto (collisionBoundaryMean alpha η) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (collisionBoundaryMajorantTendsto ha ha3)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
    unfold collisionBoundaryMean boundedSourceCollisionBoundary
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro d hd
    have hscale := (dilationSourceBounds hY hηhalf hd).1
    exact div_nonneg (by positivity) (hY.trans hscale)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    have hM : (0 : ℝ)<(words η Y).card := by
      exact_mod_cast wordsCardPositive hη (by linarith) Y
    unfold collisionBoundaryMean
    apply (div_le_iff₀ hM).mpr
    calc
      _ ≤ ∑_d∈words η Y,collisionBoundaryMajorant alpha Y := by
        apply sum_le_sum
        intro d hd
        exact collisionBoundaryLeMajorant hY (dilationSourceBounds hY.le hηhalf hd).1
      _ = _ := by simp; ring

end LambertDigits.Additive.Nonlinear

#print axioms LambertDigits.Additive.Nonlinear.powerDilationCollisionMeanTendsto
#print axioms LambertDigits.Additive.Nonlinear.collisionBoundaryMeanTendsto
