import LambertDigits.Additive.ColoredPoissonActive
import LambertDigits.Additive.ActiveRemainderBounds
import LambertDigits.Arithmetic.Model.PoissonRates

/-! # Kernel rates for the actual active coloured reference atoms

The scalar parameter index only reuses existing elementary rate estimates.
All Poisson atoms and all sample sizes retain the genuine active model.
-/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the scalar
parameter index tends to infinity on every real output scale. -/
theorem parameterIndexTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (parameterIndex w) atTop atTop :=
  Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp (activeScaleTendsto hdiv))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), positivity
of the actual reference-atom envelope. -/
theorem atomEnvelopePositive {w : ℕ → ℕ} {C : ℕ} {Y : ℝ}
    (hC : 0 < C) (hμ : 0 < windowMass w Y) :
    0 < activePoissonAtomEnvelope w C Y := by
  unfold activePoissonAtomEnvelope
  positivity

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true
active mean eventually exceeds half of the active reciprocal mass. -/
theorem windowMassGeHalfEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    ∀ᶠ Y : ℝ in atTop, activeScale w Y / 2 ≤ windowMass w Y := by
  have hr := (tendsto_order.mp (activeWindowRatio hdiv)).1 (1/2) (by norm_num)
  filter_upwards [hr,(activeScaleTendsto hdiv).eventually_gt_atTop 0]
    with Y hr hξ
  have h := (lt_div_iff₀ hξ).mp hr
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
logarithmic antipinning denominator of the genuine weighted-colour law. -/
theorem atomLogLower {w : ℕ → ℕ} {C : ℕ} {Y : ℝ}
    (hC : 0 < C) (hξ : 0 < activeScale w Y)
    (hν : 16 + 4*Real.log (C : ℝ) ≤ logScale w Y)
    (hμ : activeScale w Y / 2 ≤ windowMass w Y) :
    logScale w Y / 4 ≤ Real.log (1 / activePoissonAtomEnvelope w C Y) := by
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hμpos : 0 < windowMass w Y := (by positivity : 0 < activeScale w Y/2).trans_le hμ
  have hs : 0 < Real.sqrt (windowMass w Y) := Real.sqrt_pos.mpr hμpos
  have hsc : 0 < Real.sqrt (C : ℝ) := Real.sqrt_pos.mpr hCR
  have heq : 1 / activePoissonAtomEnvelope w C Y =
      Real.sqrt (windowMass w Y) / (2 * Real.sqrt (C : ℝ)) := by
    unfold activePoissonAtomEnvelope
    field_simp
  rw [heq,Real.log_div hs.ne' (by positivity : 2*Real.sqrt (C : ℝ) ≠ 0),
    Real.log_sqrt hμpos.le,Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hsc.ne',
    Real.log_sqrt hCR.le]
  have hl := Real.log_le_log (by positivity : 0 < activeScale w Y/2) hμ
  rw [Real.log_div hξ.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hl
  change logScale w Y - Real.log 2 ≤ Real.log (windowMass w Y) at hl
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlogC : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg (by exact_mod_cast hC)
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), uniform
logarithmic control of the actual atom envelope through all real scales. -/
theorem atomLogLowerEventually {w : ℕ → ℕ} {C : ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (hC : 0 < C) :
    ∀ᶠ Y : ℝ in atTop,
      logScale w Y / 4 ≤ Real.log (1 / activePoissonAtomEnvelope w C Y) := by
  filter_upwards [(activeScaleTendsto hdiv).eventually_gt_atTop 0,
    (logScaleTendsto hdiv).eventually_ge_atTop (16+4*Real.log (C : ℝ)),
    windowMassGeHalfEventually hdiv] with Y hξ hν hμ
  exact atomLogLower hC hξ hν hμ

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the scalar
entropy and co-degree rates transfer without changing the source scale. -/
theorem activeEntropyRates {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (fun Y : ℝ => rhoMajorant (parameterIndex w Y) *
      Real.log (cap w Y + 1)) atTop (𝓝 0) ∧
    Tendsto (fun Y : ℝ => (2*B1 (parameterIndex w Y)+1) *
      rhoMajorant (parameterIndex w Y) * Real.log (cap w Y + 1)) atTop (𝓝 0) := by
  constructor
  · simpa only [Function.comp_def, ← capEqPaper] using budget_rate_tendsto.comp (parameterIndexTendsto hdiv)
  · simpa only [Function.comp_def, ← capEqPaper] using codegree_budget_rate_tendsto.comp (parameterIndexTendsto hdiv)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a fixed
colour bound costs at most a factor two in the cap entropy eventually. -/
theorem coloredCapLogBoundEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      Real.log (C * cap w Y + 1 : ℝ) ≤ 2 * Real.log (cap w Y + 1 : ℝ) := by
  have hcap : Tendsto (cap w) atTop atTop := by
    simpa only [Function.comp_def, ← capEqPaper] using w_tendsto.comp (parameterIndexTendsto hdiv)
  filter_upwards [hcap.eventually_ge_atTop C] with Y hCY
  have hC : (C : ℝ) ≤ cap w Y := by exact_mod_cast hCY
  have hc : (0 : ℝ) ≤ cap w Y := Nat.cast_nonneg _
  have hbound : (C : ℝ)*cap w Y+1 ≤ (cap w Y+1 : ℝ)^2 := by nlinarith
  have h := Real.log_le_log (by positivity : 0 < (C : ℝ)*cap w Y+1) hbound
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.atomLogLowerEventually
#print axioms LambertDigits.Additive.Active.activeEntropyRates
#print axioms LambertDigits.Additive.Active.coloredCapLogBoundEventually
