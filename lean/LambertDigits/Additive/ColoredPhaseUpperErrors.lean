import LambertDigits.Additive.ColoredPhaseIntensityBounds
import LambertDigits.Additive.ColoredPhaseExceptionMeans
import LambertDigits.Additive.ActiveArithmeticNormalization

/-! # The four actual upper phase errors under the original source law -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The three actual arithmetic source costs in the upper phase comparison. -/
def upperSourceExceptionCount (E : ℕ → Prop) (w : ℕ → ℕ) (g P k : ℕ)
    (ds : Finset ℕ) (L n : ℕ) : ℕ :=
  Active.fullIncidenceExceptionCount (LambertDigits.Binary.badType P k) ds L n +
  Active.fullIncidenceExceptionCount (exceptionalPrimeSource w g P) ds L n +
  Active.commonSourceDiscardCount E ds L n

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Each of the three source costs is charged at most once per true incidence. -/
theorem upperSourceExceptionCountBound (E : ℕ → Prop) (w : ℕ → ℕ) (g P k : ℕ)
    (ds : Finset ℕ) (L n : ℕ) :
    upperSourceExceptionCount E w g P k ds L n ≤ 3 * (ds.card * L) := by
  have hw := fullExceptionCountLe (LambertDigits.Binary.badType P k) ds L n
  have ht := fullExceptionCountLe (exceptionalPrimeSource w g P) ds L n
  have he : Active.commonSourceDiscardCount E ds L n ≤ ds.card * L := by
    rw [Active.commonSourceDiscardCountEq]
    split_ifs <;> omega
  unfold upperSourceExceptionCount
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual four upper loss sums are bounded by the three literal source
costs and one full-vector coupling failure, without an offset factor. -/
theorem coloredUpperLossSourceBound (E : ℕ → Prop) (w : ℕ → ℕ)
    (g P k Q C cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ) (L a : ℕ)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ))
    (hcover : ∀ dj ∈ incidences ds L, sourceShift dj.1 a dj.2 ∈ T)
    (hgood : ∀ n : ℕ, ¬E n → ∀ t : Offset T,
      coloredArithmeticGood w C cap Q cutoff upper n t.val) :
    (∑ t : Offset T,
      coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a nz t) ≤
      upperSourceExceptionCount E w g P k ds L nz.1 +
      if weightedPrimeCounts w T primes nz.1 ≠ collapseColors C T nz.2 then ds.card * L else 0 := by
  have hfull : (∑ t : Offset T, (shiftIncidences ds L a t.val).card) = ds.card * L := by
    simpa only [filter_true, card_incidences] using
      fullSourceFiberFilteredSum ds T L a (fun _ => True) hcover
  have harith : (∑ t : Offset T,
      if coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val then 0
      else (shiftIncidences ds L a t.val).card) ≤
        Active.commonSourceDiscardCount E ds L nz.1 := by
    rw [Active.commonSourceDiscardCountEq]
    by_cases hE : E nz.1
    · rw [if_pos hE, ← hfull]
      apply sum_le_sum
      intro t _
      split_ifs <;> omega
    · simp only [if_neg hE, hgood nz.1 hE, ite_true, sum_const_zero, le_refl]
  simp only [coloredUpperOffsetLoss, sum_add_distrib]
  rw [coloredFullWildSourcesSum P k ds T L a nz.1 hcover,
    coloredFullThinSourcesSum w g P ds T L a nz.1 hcover,
    coloredFullCouplingLossSum w C ds T primes L a nz hcover]
  change Active.fullIncidenceExceptionCount (LambertDigits.Binary.badType P k) ds L nz.1 +
    Active.fullIncidenceExceptionCount (exceptionalPrimeSource w g P) ds L nz.1 + _ + _ ≤ _
  unfold upperSourceExceptionCount
  by_cases hm : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2
  <;> simp only [ne_eq, hm, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
  <;> omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine upper loss mean is controlled by its three original AP-source
costs and the one already proved whole-vector colour coupling error. -/
theorem coloredUpperLossMeanAtClass (E : ℕ → Prop) (w : ℕ → ℕ)
    (g P k Q C cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (L : ℕ) (a : Fin Q) {N ξ : ℝ}
    (K : ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (hcover : ∀ dj ∈ incidences ds L, sourceShift dj.1 a.val dj.2 ∈ T)
    (hgood : ∀ n : ℕ, ¬E n → ∀ t : Offset T,
      coloredArithmeticGood w C cap Q cutoff upper n t.val) :
    K.law.mean (fun nz => ((∑ t : Offset T,
      coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a.val nz t : ℕ) : ℝ)) ≤
      classesMean N Q a.val (fun n => (upperSourceExceptionCount E w g P k ds L n : ℝ)) +
      ((ds.card : ℝ) * L) * (4 / ξ ^ 4) := by
  let M := ds.card * L
  let source : ℕ × (Offset T × Fin (C + 1) → ℕ) → ℝ :=
    fun nz => (upperSourceExceptionCount E w g P k ds L nz.1 : ℝ)
  let mismatch : ℕ × (Offset T × Fin (C + 1) → ℕ) → Prop :=
    fun nz => weightedPrimeCounts w T primes nz.1 ≠ collapseColors C T nz.2
  let fail : ℕ × (Offset T × Fin (C + 1) → ℕ) → ℝ :=
    fun nz => if mismatch nz then (M : ℝ) else 0
  let loss : ℕ × (Offset T × Fin (C + 1) → ℕ) → ℝ :=
    fun nz => ((∑ t : Offset T,
      coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a.val nz t : ℕ) : ℝ)
  have hsource : Summable (fun nz => K.law.mass nz * source nz) :=
    K.law.mean_summable_bounded source (3 * M : ℝ)
      (fun _ => Nat.cast_nonneg _) (fun nz => by
        dsimp only [source, M]
        exact_mod_cast upperSourceExceptionCountBound E w g P k ds L nz.1)
  have hfail : Summable (fun nz => K.law.mass nz * fail nz) := by
    apply K.law.mean_summable_bounded fail (M : ℝ)
    · intro nz
      dsimp [fail]
      split_ifs <;> positivity
    · intro nz
      dsimp [fail]
      split_ifs
      · exact le_rfl
      · exact Nat.cast_nonneg M
  have hpoint (nz) : loss nz ≤ source nz + fail nz := by
    have h := coloredUpperLossSourceBound E w g P k Q C cap cutoff upper ds T primes L a.val nz hcover hgood
    dsimp [loss, source, fail, mismatch, M]
    exact_mod_cast h
  have hdom : Summable (fun nz => K.law.mass nz * (source nz + fail nz)) := by
    simpa only [mul_add] using hsource.add hfail
  have hloss : Summable (fun nz => K.law.mass nz * loss nz) :=
    Summable.of_nonneg_of_le (fun nz => mul_nonneg (K.law.nonneg nz) (Nat.cast_nonneg _))
      (fun nz => mul_le_mul_of_nonneg_left (hpoint nz) (K.law.nonneg nz)) hdom
  have hfailMean : K.law.mean fail = (M : ℝ) * K.law.eventMass mismatch := by
    unfold DiscreteDistribution.mean DiscreteDistribution.eventMass
    rw [← tsum_mul_left]
    apply tsum_congr
    intro nz
    by_cases hn : mismatch nz <;> simp only [fail, hn, ite_true, ite_false, mul_zero, zero_mul] <;> ring
  calc
    _ = K.law.mean loss := rfl
    _ ≤ K.law.mean (fun nz => source nz + fail nz) :=
      K.law.mean_le_mean _ _ hloss hdom hpoint
    _ = K.law.mean source + K.law.mean fail := K.law.mean_add _ _ hsource hfail
    _ = classesMean N Q a.val (fun n => (upperSourceExceptionCount E w g P k ds L n : ℝ)) +
        (M : ℝ) * K.law.eventMass mismatch := by
      dsimp only [source]
      rw [coloredSourceMean K _ (3 * M : ℝ)
        (fun _ => Nat.cast_nonneg _)
        (fun n => by exact_mod_cast upperSourceExceptionCountBound E w g P k ds L n),
        hfailMean]
    _ ≤ _ := by
      apply add_le_add le_rfl
      simpa only [M, Nat.cast_mul, mismatch] using mul_le_mul_of_nonneg_left
        (weightedColorCouplingError w C T primes hC K) (Nat.cast_nonneg M)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The three actual source costs split linearly under the unchanged AP mean. -/
theorem upperSourceExceptionSampleMean (E : ℕ → Prop) (w : ℕ → ℕ)
    (g P k : ℕ) (ds : Finset ℕ) (L : ℕ) (N : ℝ) (Q : ℕ) :
    samplesMean N Q (fun n => (upperSourceExceptionCount E w g P k ds L n : ℝ)) =
      samplesMean N Q (fun n => (Active.fullIncidenceExceptionCount (LambertDigits.Binary.badType P k) ds L n : ℝ)) +
      samplesMean N Q (fun n => (Active.fullIncidenceExceptionCount (exceptionalPrimeSource w g P) ds L n : ℝ)) +
      samplesMean N Q (fun n => (Active.commonSourceDiscardCount E ds L n : ℝ)) := by
  simp only [upperSourceExceptionCount, Nat.cast_add, samplesMean, classesMean,
    sum_add_distrib, add_div, mul_add]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual normalized upper error is bounded by the three literal source
costs and the one whole-vector coupling rate with its exact incidence ratio. -/
theorem coloredUpperLossMeanLeSource (E : ℕ → Prop) (w : ℕ → ℕ)
    (g P k Q C cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ) (hQ : 0 < Q) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (hcover : ∀ a : Fin Q, ∀ dj ∈ incidences ds L, sourceShift dj.1 a.val dj.2 ∈ T)
    (hgood : ∀ n : ℕ, ¬E n → ∀ t : Offset T,
      coloredArithmeticGood w C cap Q cutoff upper n t.val) :
    coloredUpperLossMean w g P k Q C cap cutoff upper ds T primes hC x₀ ell L K ≤
      samplesMean N Q (fun n => (upperSourceExceptionCount E w g P k ds L n : ℝ)) /
        (phaseCellCount ds x₀ ell g : ℝ) +
      (((ds.card : ℝ) * L) / (phaseCellCount ds x₀ ell g : ℝ)) * (4 / ξ ^ 4) := by
  have hmean (a : Fin Q) := coloredUpperLossMeanAtClass E w g P k Q C cap cutoff upper ds T primes hC
    L a (K a) (hcover a) hgood
  have hsum := sum_le_sum (s := (univ : Finset (Fin Q))) (fun a _ => hmean a)
  have havg := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Q : ℝ))
  have hsource : (1 / (Q : ℝ)) * ∑ a : Fin Q,
      classesMean N Q a.val (fun n => (upperSourceExceptionCount E w g P k ds L n : ℝ)) =
        samplesMean N Q (fun n => (upperSourceExceptionCount E w g P k ds L n : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun a => classesMean N Q a (fun n => (upperSourceExceptionCount E w g P k ds L n : ℝ)))]
    rfl
  have hconst : (1 / (Q : ℝ)) * ∑ _a : Fin Q,
      ((ds.card : ℝ) * L) * (4 / ξ ^ 4) = ((ds.card : ℝ) * L) * (4 / ξ ^ 4) := by
    have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [sum_add_distrib, mul_add, hsource, hconst] at havg
  have hdiv := div_le_div_of_nonneg_right havg (Nat.cast_nonneg (phaseCellCount ds x₀ ell g))
  rw [add_div] at hdiv
  simp_rw [Nat.cast_sum] at hdiv
  unfold coloredUpperLossMean
  convert hdiv using 1 <;> ring

end LambertDigits.Additive
