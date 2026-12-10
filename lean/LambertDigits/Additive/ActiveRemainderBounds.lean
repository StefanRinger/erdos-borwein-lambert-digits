import LambertDigits.Additive.ActiveRemainderCounts
import LambertDigits.Additive.ActiveCoupling
import LambertDigits.Arithmetic.Model.ExceptionRates

/-! # The real active reciprocal tail and the literal remainder cap rate -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine active reciprocal tail up to the actual maximal shifted source height. -/
def remainderReciprocalMass (w : ℕ → ℕ) (Y : ℝ) : ℝ :=
  ∑ p ∈ largeActivePrimes w (windowUpper w Y) ⌊3 * sampleScale w Y⌋₊, (p : ℝ)⁻¹

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual model window and upper active tail are disjoint parts of the source prefix. -/
theorem activeTailMassLeSourceDifference {w : ℕ → ℕ} {Y X : ℝ}
    (hY : 0 ≤ Y) (hX : 0 ≤ X) (hUX : windowUpper w Y ≤ X) :
    (∑ p ∈ largeActivePrimes w (windowUpper w Y) ⌊X⌋₊, (p : ℝ)⁻¹) ≤
      activeScale w X - windowMass w Y := by
  let A := largeActivePrimes w (windowUpper w Y) ⌊X⌋₊
  let B := primeWindow w Y
  let F := LambertDigits.Pisot.Transfer.activePrimes (fun p => (w p : ℤ)) X
  have hdisjoint : Disjoint B A := by
    apply Finset.disjoint_left.mpr
    intro p hpB hpA
    have hb := (memPrimeWindow hY p).mp hpB
    have ha := (Finset.mem_filter.mp hpA).2.1
    exact (not_lt_of_ge hb.2.2.1) ha
  have hsubset : B ∪ A ⊆ F := by
    intro p hp
    apply (LambertDigits.Pisot.Transfer.mem_active_primes hX p).mpr
    rcases Finset.mem_union.mp hp with hpB | hpA
    · have hp' := (memPrimeWindow hY p).mp hpB
      exact ⟨hp'.1,hp'.2.2.1.trans hUX,by exact_mod_cast hp'.2.2.2⟩
    · have hp' := Finset.mem_filter.mp hpA
      have hpP := Nat.mem_primesLE.mp hp'.1
      exact ⟨hpP.2,(by exact_mod_cast hpP.1 : (p : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans
        (Nat.floor_le hX),by exact_mod_cast hp'.2.2⟩
  have hsum : (∑ p ∈ B ∪ A, (p : ℝ)⁻¹) ≤ ∑ p ∈ F, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  rw [Finset.sum_union hdisjoint] at hsum
  have he := activeIndicatorMass w X
  dsimp only [LambertDigits.Pisot.Transfer.activeMass] at he
  change (∑ p ∈ primeWindow w Y, (p : ℝ)⁻¹) +
      (∑ p ∈ largeActivePrimes w (windowUpper w Y) ⌊X⌋₊, (p : ℝ)⁻¹) ≤
    ∑ p ∈ LambertDigits.Pisot.Transfer.activePrimes (fun p => (w p : ℤ)) X, (p : ℝ)⁻¹ at hsum
  change _ ≤ activeScale w X - ∑ p ∈ primeWindow w Y, (p : ℝ)⁻¹
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual active upper-tail reciprocal mass is O(log ξ). -/
theorem remainderReciprocalMassBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      remainderReciprocalMass w Y ≤ 16 * logScale w Y + K := by
  obtain ⟨K,hK,hloss⟩ := activeWindowLoss hdiv
  refine ⟨K+Real.log 2+1,by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],?_⟩
  filter_upwards [hloss,sourceActiveMassBounds hdiv 3 (by norm_num),
    sourceScaleBounds hdiv 3 (by norm_num),windowUpperLeOutput hdiv,
    eventually_gt_atTop (0 : ℝ)] with Y hwindow hsource hN hU hY
  have htail := activeTailMassLeSourceDifference hY.le
    (show 0 ≤ 3 * sampleScale w Y by positivity [sampleScalePos (w := w) hY])
    (hU.trans hN.1)
  change remainderReciprocalMass w Y ≤ activeScale w (3 * sampleScale w Y) - windowMass w Y at htail
  change _ ≤ 16 * Real.log (activeScale w Y) + (K+Real.log 2+1)
  linarith [hwindow.2,hsource.2]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every fixed active power is eventually below the output scale. -/
theorem activePowerLeOutput {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, activeScale w Y ^ k ≤ Y := by
  filter_upwards [activeScaleUpper w,(activeScaleTendsto hdiv).eventually_gt_atTop 0,
    (LambertDigits.Pisot.Transfer.exp_half_div_pow_tendsto (activeScaleTendsto hdiv) k).eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with Y hupper hξ hexp hY
  have hpoly : activeScale w Y ^ k ≤ Real.exp (activeScale w Y/2) := by
    simpa only [one_mul] using (le_div_iff₀ (pow_pos hξ k)).mp hexp
  calc
    _ ≤ Real.exp (activeScale w Y/2) := hpoly
    _ ≤ Real.exp (Real.log (Real.log Y)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.log Y := Real.exp_log (Real.log_pos hY)
    _ ≤ Y := Real.log_le_self (by linarith)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every actual offset fits the true source sample. -/
theorem offsetsLeSample {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop, ∀ t ∈ offsets w C g Y, (t : ℝ) ≤ sampleScale w Y := by
  filter_upwards [offsetsCardBound hdiv hC hg,activePowerLeOutput hdiv 3,
    eventually_ge_atTop (0 : ℝ)] with Y hcard hpower hY t ht
  have htcard : t ≤ (offsets w C g Y).card := by
    simpa only [offsets,Finset.card_range] using (Finset.mem_range.mp ht).le
  exact (by exact_mod_cast htcard : (t : ℝ) ≤ (offsets w C g Y).card).trans
    (hcard.trans (hpower.trans (outputScaleLeSample hY)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true AP modulus is small enough for the original point-mass inequality. -/
theorem sourceModulusSmall {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    ∀ᶠ Y : ℝ in atTop, 4 * (modulus w Y : ℝ) ≤ sampleScale w Y := by
  filter_upwards [modulusPowerBound hdiv (1/2) (by norm_num),
    (sampleScaleTendsto hdiv).eventually_ge_atTop 16] with Y hQ hN
  have hN0 : 0 ≤ sampleScale w Y := by linarith
  have hQsqrt : (modulus w Y : ℝ) ≤ Real.sqrt (sampleScale w Y) := by
    simpa only [Real.sqrt_eq_rpow] using hQ
  have hsqrt := Real.sqrt_nonneg (sampleScale w Y)
  have hsq := Real.sq_sqrt hN0
  have hfour : 4 ≤ Real.sqrt (sampleScale w Y) := by nlinarith
  nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the inherited cap is the identical scalar function at the auxiliary parameter index. -/
theorem capEqPaper (w : ℕ → ℕ) (Y : ℝ) :
    cap w Y = LambertDigits.Arithmetic.Model.PaperParameter.w (parameterIndex w Y) := by
  simp only [cap,LambertDigits.Arithmetic.Model.PaperParameter.w,parameterIndexNu]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the inherited exponential cap rate absorbs the actual cubic offset count. -/
theorem activeCubicCapRate {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (A : ℝ) :
    Tendsto (fun Y : ℝ => activeScale w Y ^ 3 * (3/2 : ℝ)^(-(cap w Y : ℝ)) *
      Real.exp (A * logScale w Y)) atTop (𝓝 0) := by
  have hindex : Tendsto (parameterIndex w) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp (activeScaleTendsto hdiv))
  have h := (LambertDigits.Arithmetic.Model.PaperParameter.cap_rate_tendsto (z := 3/2) (by norm_num) 0 A).comp hindex
  change Tendsto (fun Y : ℝ =>
    (LambertDigits.Arithmetic.Model.PaperParameter.lambda (parameterIndex w Y)) ^ ((0 : ℝ)+3) *
    (3/2 : ℝ)^(-(LambertDigits.Arithmetic.Model.PaperParameter.w (parameterIndex w Y) : ℝ)) *
    Real.exp (A * LambertDigits.Arithmetic.Model.PaperParameter.nu (parameterIndex w Y))) atTop (𝓝 0) at h
  simpa only [zero_add,parameterIndexLambda,parameterIndexNu,
    ← capEqPaper,show (3 : ℝ) = (3 : ℕ) by norm_num,Real.rpow_natCast] using h

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.remainderReciprocalMassBound
#print axioms LambertDigits.Additive.Active.sourceModulusSmall
#print axioms LambertDigits.Additive.Active.activeCubicCapRate
