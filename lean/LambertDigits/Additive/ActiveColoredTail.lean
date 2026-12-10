import LambertDigits.Additive.ColoredPoissonTail
import LambertDigits.Additive.ColoredPoissonActive

/-! # The weighted model-tail loss at the literal active landing margin -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators Topology

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
logarithmic-square cap is negligible compared with the active mass ξ. -/
theorem activeCapDivScaleTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    Tendsto (fun Y : ℝ => (Active.cap w Y : ℝ) / Active.activeScale w Y)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun Y : ℝ =>
      Active.logScale w Y ^ 2 / Active.activeScale w Y) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
      (Active.activeScaleTendsto hdiv)
    simpa only [Real.rpow_two, Real.rpow_one, Function.comp_def, Active.logScale] using h
  have hone : Tendsto (fun Y : ℝ => 1 / Active.activeScale w Y) atTop (𝓝 0) :=
    (Active.activeScaleTendsto hdiv).const_div_atTop 1
  have hupper : Tendsto (fun Y : ℝ =>
      (Active.logScale w Y ^ 2 + 1) / Active.activeScale w Y) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hlog.add hone
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [(Active.activeScaleTendsto hdiv).eventually_gt_atTop 0]
      with Y hY
    exact div_nonneg (Nat.cast_nonneg _) hY.le
  · filter_upwards [(Active.activeScaleTendsto hdiv).eventually_gt_atTop 0]
      with Y hY
    apply div_le_div_of_nonneg_right _ hY.le
    exact (Nat.ceil_lt_add_one (sq_nonneg (Active.logScale w Y))).le

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal
central weighted Poisson cut after the small part and arithmetic tail caps. -/
def activeColoredTailCut (w : ℕ → ℕ) (C Csmall : ℕ) (Y : ℝ) : ℕ :=
  Active.margin w (Csmall : ℝ) Y - (Csmall + C) * Active.cap w Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal
margin leaves at least six active-scale units after division by C. -/
theorem activeColoredTailCutLower {w : ℕ → ℕ} {C Csmall : ℕ}
    (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    ∀ᶠ Y : ℝ in atTop,
      (Csmall + C) * Active.cap w Y ≤ Active.margin w (Csmall : ℝ) Y ∧
      6 * Active.activeScale w Y ≤ ((activeColoredTailCut w C Csmall Y / C : ℕ) : ℝ) := by
  have hCposR : (0 : ℝ) < C := Nat.cast_pos.mpr hCpos
  have hCCR : (C : ℝ) ≤ Csmall := by exact_mod_cast hCC
  have hsmall : Tendsto (fun Y : ℝ => ((Csmall + C : ℕ) : ℝ) *
      ((Active.cap w Y : ℝ) / Active.activeScale w Y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (activeCapDivScaleTendsto hdiv).const_mul ((Csmall + C : ℕ) : ℝ)
  filter_upwards [(Active.activeScaleTendsto hdiv).eventually_ge_atTop 1,
    hsmall.eventually (ge_mem_nhds hCposR)] with Y hξ hsmallY
  have hξ0 : 0 < Active.activeScale w Y := lt_of_lt_of_le zero_lt_one hξ
  have hcost : ((Csmall + C : ℕ) : ℝ) * Active.cap w Y ≤
      (C : ℝ) * Active.activeScale w Y := by
    rw [← mul_div_assoc] at hsmallY
    exact (div_le_iff₀ hξ0).mp hsmallY
  have hmargin : 8 * (C : ℝ) * Active.activeScale w Y ≤
      (Active.margin w (Csmall : ℝ) Y : ℝ) := by
    calc
      _ ≤ (8 * (Csmall : ℝ) + 8) * Active.activeScale w Y :=
        mul_le_mul_of_nonneg_right (by linarith) hξ0.le
      _ ≤ _ := Nat.le_ceil _
  have hcostNat : (Csmall + C) * Active.cap w Y ≤
      Active.margin w (Csmall : ℝ) Y := by
    have h : ((Csmall + C : ℕ) : ℝ) * Active.cap w Y ≤
        (Active.margin w (Csmall : ℝ) Y : ℝ) := by
      nlinarith [mul_pos hCposR hξ0]
    exact_mod_cast h
  have hcut : 7 * (C : ℝ) * Active.activeScale w Y ≤
      (activeColoredTailCut w C Csmall Y : ℝ) := by
    rw [activeColoredTailCut, Nat.cast_sub hcostNat, Nat.cast_mul]
    linarith
  have hceil : (⌈6 * Active.activeScale w Y⌉₊ : ℝ) ≤
      6 * Active.activeScale w Y + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hcutNat : C * ⌈6 * Active.activeScale w Y⌉₊ ≤
      activeColoredTailCut w C Csmall Y := by
    have h : (C : ℝ) * (⌈6 * Active.activeScale w Y⌉₊ : ℝ) ≤
        (activeColoredTailCut w C Csmall Y : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hceil hCposR.le
      nlinarith [mul_nonneg hCposR.le (sub_nonneg.mpr hξ)]
    exact_mod_cast h
  have hdivcut : ⌈6 * Active.activeScale w Y⌉₊ ≤ activeColoredTailCut w C Csmall Y / C :=
    (Nat.le_div_iff_mul_le hCpos).2 (by simpa only [Nat.mul_comm] using hcutNat)
  exact ⟨hcostNat, (Nat.le_ceil _).trans (Nat.cast_le.mpr hdivcut)⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine
weighted model-tail envelope, with the exact integer margin cut. -/
def activeColoredTailRate (w : ℕ → ℕ) (C Csmall : ℕ) (Y : ℝ) : ℝ :=
  Real.exp (Active.windowMass w Y) / (2 : ℝ) ^ (activeColoredTailCut w C Csmall Y / C)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the model-tail
envelope is at most exp(-ξ) at every sufficiently large real scale. -/
theorem activeColoredTailRateLeExp {w : ℕ → ℕ} {C Csmall : ℕ}
    (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    ∀ᶠ Y : ℝ in atTop, activeColoredTailRate w C Csmall Y ≤
      Real.exp (-Active.activeScale w Y) := by
  filter_upwards [activeColoredTailCutLower hCpos hCC hdiv,
    Active.activeWindowBounds hdiv] with Y hcut hmean
  exact coloredPoissonTailRateLeExp
    (hmean.2.trans (by linarith [Active.activeScaleNonneg w Y])) hcut.2

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
weighted Poisson boundary loss tends to zero through all real scales. -/
theorem activeColoredTailRateTendsto {w : ℕ → ℕ} {C Csmall : ℕ}
    (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    Tendsto (activeColoredTailRate w C Csmall) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun Y => by
    unfold activeColoredTailRate
    positivity)) (activeColoredTailRateLeExp hCpos hCC hdiv)
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (Active.activeScaleTendsto hdiv)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the original
joint colour coupling obeys the explicit boundary-loss bound at every offset;
its arithmetic remainder is never made independent. -/
theorem activeColoredPoissonTailEventually {w : ℕ → ℕ} {C Csmall : ℕ}
    (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    ∀ᶠ Y : ℝ in atTop, ∀ (T : Finset ℕ)
      (hC : ∀ p ∈ Active.primeWindow w Y, w p ≤ C)
      (N : ℝ) (Q : ℕ) (a : Fin Q)
      (K : ColorModelCoupling N (Active.activeScale w Y) Q T (Active.primeWindow w Y)
        (valueColor w C (Active.primeWindow w Y) hC) a) (t : Offset T),
      K.law.eventMass (fun nz => activeColoredTailCut w C Csmall Y <
        collapseColors C T nz.2 t) ≤ Real.exp (-Active.activeScale w Y) := by
  filter_upwards [activeColoredTailRateLeExp hCpos hCC hdiv]
    with Y hrate T hC N Q a K t
  have htail := coloredPoissonTailLe w C hCpos T (Active.primeWindow w Y) hC K t
    (activeColoredTailCut w C Csmall Y)
  rw [activeWindowMeanEq] at htail
  exact htail.trans hrate

end LambertDigits.Additive
