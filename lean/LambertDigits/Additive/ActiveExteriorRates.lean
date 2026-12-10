import LambertDigits.Additive.ActiveExteriorSources
import LambertDigits.Additive.ActiveRemainderScale

/-! # Vanishing actual active exterior-source loss -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the active mass at the real exterior-source height 6Y exceeds ξ(Y) by only a fixed bounded amount. -/
theorem exteriorSourceActiveMassBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    ∀ᶠ Y : ℝ in atTop,
      activeScale w (6*Y) ≤ activeScale w Y + Real.log 2 + 1 := by
  filter_upwards [sourceActiveMassBounds hdiv 6 (by norm_num),eventually_ge_atTop (0 : ℝ)]
    with Y hmass hY
  have hscale : 6*Y ≤ 6*sampleScale w Y :=
    mul_le_mul_of_nonneg_left (outputScaleLeSample (w := w) hY) (by norm_num)
  have hmono := LambertDigits.Normality.Divergence.activeMass_sub_bounds (primeSet w) (by positivity : 0 ≤ 6*Y) hscale
  change 0 ≤ (2+activeScale w (6*sampleScale w Y))-(2+activeScale w (6*Y)) ∧ _ at hmono
  linarith [hmass.2,hmono.1]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual exterior-source envelope tends to zero for every divergent active set, even when ξ grows arbitrarily slowly. -/
theorem exteriorErrorTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C P k : ℕ) :
    Tendsto (exteriorError w C P k) atTop (𝓝 0) := by
  let B := primePreservingBound w C P k
  let A : ℝ := Real.log (3/2)*(P.primesLE.card : ℝ) + (Real.log 2+1)/2 + momentError (3/2)
  have hB : (0 : ℝ) < B := by exact_mod_cast (primePreservingBoundLower w C P k).1
  have h2 : Tendsto (fun Y => 2*activeScale w Y) atTop atTop :=
    (activeScaleTendsto hdiv).const_mul_atTop (by norm_num)
  have hzero : Tendsto (fun Y => (12*Real.exp A)*Real.exp (-(2*activeScale w Y))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (12*Real.exp A)
  apply squeeze_zero' (Eventually.of_forall (fun Y => by unfold exteriorError; positivity)) ?_ hzero
  filter_upwards [exteriorSourceActiveMassBound hdiv] with Y hmass
  have hξ := activeScaleNonneg w Y
  have hx : (8*(B : ℝ)+8)*activeScale w Y ≤ (margin w B Y : ℝ) :=
    Nat.le_ceil _
  have hxdiv : 8*activeScale w Y ≤ (margin w B Y : ℝ)/B := by
    apply (le_div_iff₀ hB).mpr
    nlinarith
  have hlog : (1/3 : ℝ) ≤ Real.log (3/2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3/2)
    norm_num at h
    exact h
  have hlog0 : 0 ≤ Real.log (3/2) := Real.log_nonneg (by norm_num)
  have hmul1 := mul_le_mul_of_nonneg_left hxdiv hlog0
  have hmul2 := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 8*activeScale w Y by positivity)
  have hexp : Real.log (3/2)*((P.primesLE.card : ℝ)-(margin w B Y : ℝ)/B) +
      (1/2 : ℝ)*activeScale w (6*Y)+momentError (3/2) ≤ A-2*activeScale w Y := by
    dsimp [A]
    nlinarith
  calc
    exteriorError w C P k Y = 12*Real.exp
        (Real.log (3/2)*((P.primesLE.card : ℝ)-(margin w B Y : ℝ)/B) +
          (1/2 : ℝ)*activeScale w (6*Y)+momentError (3/2)) := by
      unfold exteriorError
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3/2)]
      rw [mul_assoc,←Real.exp_add]
      dsimp [B]
      congr 2
      ring
    _ ≤ 12*Real.exp (A-2*activeScale w Y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact active exterior estimate holds eventually uniformly over every retained subfamily with 0<η≤1/2. -/
theorem exteriorCellMeanEventuallyBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ 1/2 →
      exteriorCellMean (primePreservingTruncation w P k) w
        (primePreservingBound w C P k) g η Y ≤ exteriorError w C P k Y := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),sourceModulusSmall hdiv,
    phaseLengthPositiveEventually hdiv (primePreservingBound w C P k) hg] with Y hY hN hx
  intro η hη0 hη
  exact exteriorCellMeanLe w C P k hC hY hη0 hη hN hx

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal original AP mean of exterior target cells tends to zero through all real scales. -/
theorem exteriorCellMeanTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1/2) :
    Tendsto (fun Y => exteriorCellMean (primePreservingTruncation w P k) w
      (primePreservingBound w C P k) g η Y) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (exteriorCellMeanNonneg _ _ _ _ _)) ?_
    (exteriorErrorTendsto hdiv C P k)
  filter_upwards [exteriorCellMeanEventuallyBound hdiv C P k hC hg] with Y hY
  exact hY η hη0 hη

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.exteriorErrorTendsto
#print axioms LambertDigits.Additive.Active.exteriorCellMeanTendsto
