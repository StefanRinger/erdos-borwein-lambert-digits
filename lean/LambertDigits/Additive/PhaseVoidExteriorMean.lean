import LambertDigits.Additive.PhaseVoidExterior
import LambertDigits.Additive.ActiveRestorationLimits
import LambertDigits.Additive.ActiveExteriorRates
import LambertDigits.Additive.PrimePreservingActive

/-! # The real AP mean of inner voids and the proved active exterior cost -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true AP average of inner phase voids is bounded by the actual nonvalue
phase average and g times the original exterior-cell source mean. -/
theorem arithmeticPhaseInnerSampleLeOutputExterior (w : ℕ → ℕ) (ds : Finset ℕ)
    (hds : ds.Nonempty) (x₀ ell L Q : ℕ) (N : ℝ) (hQ : 0 < Q) {g : ℕ}
    (hg : 0 < g) (hx : x₀ < ell) (hphase : g ∣ ell-x₀) (b : Fin g) :
    samplesMean N Q (fun n => arithmeticPhaseInnerMean w ds x₀ ell L n n g b) ≤
      phaseOutputSampleMean (LambertDigits.Additive.Model.TameModel.emptyIndicator w) N Q ds x₀ ell g b +
        (g : ℝ) * ((∑ d ∈ ds, samplesMean N Q (fun n =>
          LambertDigits.Additive.Model.TameModel.outsideCellTest w (coverIndex d n) L x₀ ell)) / (ds.card : ℝ)) := by
  rw [← sum_point_mass_mul hQ]
  calc
    _ ≤ ∑ n ∈ sample N, pointMass N Q n *
        (phaseOutputCellMean (LambertDigits.Additive.Model.TameModel.emptyIndicator w) ds x₀ ell n g b +
          (g : ℝ) * ((∑ d ∈ ds, LambertDigits.Additive.Model.TameModel.outsideCellTest w (coverIndex d n) L x₀ ell) /
            (ds.card : ℝ))) :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
        (arithmeticPhaseInnerMeanLeOutputExterior w ds hds x₀ ell L n hg hx hphase b)
        (point_mass_nonneg N Q n)
    _ = _ := by
      unfold phaseOutputSampleMean
      simp_rw [← sum_point_mass_mul hQ]
      simp only [mul_add,sum_add_distrib]
      congr 1
      simp_rw [← mul_div_assoc,mul_sum,← sum_div]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro n hn
      ring

namespace Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Prime preservation makes the whole genuine inner sample use exactly the
original active parameters, while retaining the actual new source function. -/
theorem primePreservingInnerVoidSample {f w : ℕ → ℕ}
    (hprime : ∀ p : ℕ, p.Prime → f p = w p) (C' : ℝ) (g : ℕ)
    (η Y : ℝ) (b : Fin g) :
    innerVoidSampleMean f C' g η b Y =
      samplesMean (sampleScale w Y) (modulus w Y) (fun n =>
        arithmeticPhaseInnerMean f (phaseWordSet w η Y) (margin w C' Y)
          (wordLength w C' g Y) (phaseReadLength w C' g Y) n n g b) := by
  unfold innerVoidSampleMean phaseWordSet phaseReadLength
  simp only [primePreservingSampleScale hprime,primePreservingModulus hprime,
    primePreservingDilation hprime,primePreservingMargin hprime,primePreservingWordLength hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
For every prime-preserving source function, the genuine inner phase mean
is bounded by its actual nonvalue output mean and original exterior cost. -/
theorem primePreservingInnerVoidLeOutputExterior {f w : ℕ → ℕ}
    (hprime : ∀ p : ℕ, p.Prime → f p = w p) (C' : ℝ) {g : ℕ} (hg : 0 < g)
    {η Y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hx : margin w C' Y < wordLength w C' g Y)
    (b : Fin g) :
    innerVoidSampleMean f C' g η b Y ≤
      phaseOutputSampleMean (LambertDigits.Additive.Model.TameModel.emptyIndicator f) (sampleScale w Y) (modulus w Y)
        (phaseWordSet w η Y) (margin w C' Y) (wordLength w C' g Y) g b +
        (g : ℝ) * exteriorCellMean f w C' g η Y := by
  rw [primePreservingInnerVoidSample hprime]
  exact arithmeticPhaseInnerSampleLeOutputExterior f (phaseWordSet w η Y)
    (dilations_nonempty (dilationPos w Y) hη hη1) (margin w C' Y)
    (wordLength w C' g Y) (phaseReadLength w C' g Y) (modulus w Y) (sampleScale w Y)
    (modulusPos w Y) hg hx (phaseLengthDivisible w C' g Y) b

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual fixed prime-preserving truncation has no remaining exterior
source error through all real scales, uniformly in the chosen phase. -/
theorem truncatedInnerVoidLeOutputEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hk : 1 ≤ k) {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ b : Fin g,
      innerVoidSampleMean (primePreservingTruncation w P k) (primePreservingBound w C P k) g η b Y ≤
        phaseOutputSampleMean (LambertDigits.Additive.Model.TameModel.emptyIndicator (primePreservingTruncation w P k))
          (sampleScale w Y) (modulus w Y) (phaseWordSet w η Y)
          (margin w (primePreservingBound w C P k) Y)
          (wordLength w (primePreservingBound w C P k) g Y) g b + ε := by
  have hprime : ∀ p : ℕ, p.Prime → primePreservingTruncation w P k p = w p :=
    fun p hp => primePreservingTruncationPrime w P hk hp
  have hzero := (exteriorCellMeanTendsto hdiv C P k hC hg hη hηhalf).const_mul (g : ℝ)
  simp only [mul_zero] at hzero
  filter_upwards [phaseLengthPositiveEventually hdiv (primePreservingBound w C P k) hg,
    hzero.eventually (gt_mem_nhds hε)] with Y hx herr b
  exact (primePreservingInnerVoidLeOutputExterior hprime (primePreservingBound w C P k)
    hg hη (by linarith) hx b).trans (add_le_add le_rfl herr.le)

end Active
end LambertDigits.Additive
