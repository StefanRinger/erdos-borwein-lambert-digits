import LambertDigits.Additive.ActiveCollisionGeometry
import LambertDigits.Additive.NonlinearPairInstantiation
import LambertDigits.Additive.NonlinearPairRates

/-! # The actual nonlinear collision field inside a true source increment -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Nonlinear
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every actual
Ceiling read interval lies inside the same true cumulative source increment. -/
theorem sourceCollisionWindowBounds {alpha η Y : ℝ}
    (hY : 0<Y) (hη0 : 0≤η) (hη : η<1/2)
    (hL : (readLength alpha Y : ℝ)+1≤η*Y)
    {d n : ℕ} (hd : d∈words η Y) (hn : n∈sample (N Y)) :
    ⌊Y⌋₊≤coverIndex d n ∧
      coverIndex d n+readLength alpha Y≤⌊Active.collisionOuterScale η Y⌋₊ := by
  have hdpos := dilations_pos hd
  have hdR : (0 : ℝ)<d := by exact_mod_cast hdpos
  have hden : 0<1-η := by linarith
  have hden2 : 0<1-2*η := by linarith
  have hdD : (d : ℝ)≤D Y := by exact_mod_cast dilations_le hd
  have hnear := dilations_restricted hd
  have hlo : Y≤N Y/d := by
    apply (le_div_iff₀ hdR).mpr
    simpa only [N,mul_comm] using mul_le_mul_of_nonneg_left hdD hY.le
  have hhi : N Y/d≤Y/(1-η) := by
    apply (div_le_div_iff₀ hdR hden).mpr
    have h := mul_le_mul_of_nonneg_left hnear.le hY.le
    dsimp only [N]
    nlinarith
  have hb := cover_index_source_bounds (N_pos hY).le hdpos hn
  refine ⟨(Nat.floor_mono hlo).trans hb.1,?_⟩
  have hceil : (coverIndex d n : ℝ)≤2*(N Y/d)+1 := by
    have hbc : (coverIndex d n : ℝ)≤(⌊2*(N Y/d)⌋₊ : ℝ)+1 := by exact_mod_cast hb.2
    have hfloor := Nat.floor_le
      (show 0≤2*(N Y/d) from mul_nonneg (by norm_num) (div_nonneg (N_pos hY).le hdR.le))
    exact hbc.trans (by linarith)
  apply (Nat.le_floor_iff (show 0≤Active.collisionOuterScale η Y by
    unfold Active.collisionOuterScale; positivity)).mpr
  rw [Nat.cast_add]
  calc
    _ ≤ 2*(Y/(1-η))+η*Y := by linarith
    _ ≤ _ := Active.collisionOuterSlack hY.le hη0 hη

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
nonlinear padded length has enough fixed geometric slack at all real scales. -/
theorem sourceCollisionWindowBoundsEventually {alpha η : ℝ}
    (ha : 0<alpha) (ha3 : alpha<3) (hη : 0<η) (hηhalf : η<1/2) :
    ∀ᶠ Y : ℝ in atTop,∀d∈words η Y,∀n∈sample (N Y),
      ⌊Y⌋₊≤coverIndex d n ∧
        coverIndex d n+readLength alpha Y≤⌊Active.collisionOuterScale η Y⌋₊ := by
  filter_upwards [(readLengthOverSqrtTendsto ha ha3).eventually (ge_mem_nhds hη),
    eventually_ge_atTop (1 : ℝ)] with Y hL hY
  have hYpos : 0<Y := by linarith
  have hLsqrt : (readLength alpha Y : ℝ)+1≤η*sqrt Y := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (div_le_iff₀ (sqrt_pos.mpr hYpos)).mp hL
  have hsqrt : sqrt Y≤Y := by nlinarith [sq_sqrt hYpos.le,sqrt_nonneg Y]
  have hL' : (readLength alpha Y : ℝ)+1≤η*Y :=
    hLsqrt.trans (mul_le_mul_of_nonneg_left hsqrt hη.le)
  intro d hd n hn
  exact sourceCollisionWindowBounds hYpos hη.le hηhalf hL' hd hn

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), original
AP source pairs transfer to the literal cumulative ordered collision increment. -/
theorem sourcePairSampleLeIncrement {alpha η : ℝ} (ha : 0<alpha)
    (ha3 : alpha<3) (hη : 0<η) (hηhalf : η<1/2) :
    ∀ᶠ Y : ℝ in atTop,
      samplesMean (N Y) (Q Y) (fun n => ∑d∈words η Y,
        ((orderedSourcePairs (powerOmegaShift alpha)
          (Ioc (coverIndex d n) (coverIndex d n+readLength alpha Y))).card : ℝ))≤
      (incidenceCount alpha η Y : ℝ)*(1+4*Q Y/N Y)/Y*
        Active.collisionIncrement (powerOmegaShift alpha) η Y := by
  filter_upwards [sourceCollisionWindowBoundsEventually ha ha3 hη hηhalf,
    eventually_four_Q_le_N,eventually_gt_atTop (0 : ℝ)] with Y hwindow hN hY
  have hden : 0<1-2*η := by linarith
  have hYup : Y≤Active.collisionOuterScale η Y := by
    unfold Active.collisionOuterScale
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_nonneg hη.le hY.le]
  have h := sampleSourcePairSumLePrefixIncrement (powerOmegaShift alpha) (Q_pos Y) hN
    (words η Y) (readLength alpha Y) ⌊Y⌋₊ ⌊Active.collisionOuterScale η Y⌋₊
    (Nat.floor_mono hYup) (fun _ hd => dilations_pos hd)
    (fun _ hd => dilations_le hd) hwindow
  refine h.trans_eq ?_
  have hD : (D Y : ℝ)≠0 := by exact_mod_cast (D_pos Y).ne'
  unfold Active.collisionIncrement cumulativeOrderedPairs incidenceCount N
  rw [Nat.cast_mul]
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
cell and original AP normalization factor before the prefix transfer. -/
def orderedCollisionTransferFactor (alpha η Y : ℝ) : ℝ :=
  ((incidenceCount alpha η Y : ℝ)/cellCount alpha η Y)*(1+4*Q Y/N Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
original coupling and arithmetic error after the true cell normalization. -/
def orderedCollisionTransferError (alpha η Y : ℝ) : ℝ :=
  ((incidenceCount alpha η Y : ℝ)/cellCount alpha η Y)*pairCouplingError alpha Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
source increment factor tends to one without any collision input. -/
theorem orderedCollisionTransferFactorTendsto {alpha η : ℝ} (ha : 0<alpha)
    (ha3 : alpha<3) (hη : 0<η) (hη1 : η≤1) :
    Tendsto (orderedCollisionTransferFactor alpha η) atTop (𝓝 1) := by
  have hq : Tendsto (fun Y => 4*(Q Y : ℝ)/N Y) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using Q_div_N_tendsto.const_mul (4 : ℝ)
  unfold orderedCollisionTransferFactor
  simpa only [mul_one,add_zero] using
    (incidenceRatioTendsto ha ha3 hη hη1).mul (hq.const_add 1)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
normalized pair-transfer error tends to zero without AS. -/
theorem orderedCollisionTransferErrorTendsto {alpha η : ℝ} (ha : 0<alpha)
    (ha3 : alpha<3) (hη : 0<η) (hη1 : η≤1) :
    Tendsto (orderedCollisionTransferError alpha η) atTop (𝓝 0) := by
  unfold orderedCollisionTransferError
  simpa only [mul_zero] using
    (incidenceRatioTendsto ha ha3 hη hη1).mul (pairCouplingErrorTendsto ha ha3)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
field pair moment transfers to a genuine prefix increment with only proved
vanishing errors, uniformly in the common coupling. -/
theorem fieldPairLeIncrementEventually {alpha η : ℝ} (ha : 0<alpha)
    (ha3 : alpha<3) (hη : 0<η) (hηhalf : η<1/2) :
    ∀ᶠ Y : ℝ in atTop,∀K : Couplings alpha Y,
      (field alpha η Y K).Ptwo/cellCount alpha η Y≤
        orderedCollisionTransferFactor alpha η Y*
          (Active.collisionIncrement (powerOmegaShift alpha) η Y/Y)+
        orderedCollisionTransferError alpha η Y := by
  filter_upwards [fieldPairLeSourcesEventually alpha η,
    sourcePairSampleLeIncrement ha ha3 hη hηhalf] with Y hf hs K
  have h := (hf K).trans (add_le_add hs le_rfl)
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq ?_
  unfold orderedCollisionTransferFactor orderedCollisionTransferError pairCouplingError
  ring

end LambertDigits.Additive.Nonlinear

#print axioms LambertDigits.Additive.Nonlinear.fieldPairLeIncrementEventually
#print axioms LambertDigits.Additive.Nonlinear.orderedCollisionTransferErrorTendsto
