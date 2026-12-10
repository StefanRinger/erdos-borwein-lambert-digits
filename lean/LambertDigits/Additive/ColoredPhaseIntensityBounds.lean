import LambertDigits.Additive.ColoredPhaseIntensity
import LambertDigits.Additive.ColoredPhaseMeanBounds

/-! # The two concrete intensity bounds for the actual phase reading field

The principal terms are exact original residue means. The remaining terms
are explicitly the true coupled means of the actual finite loss counts.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses LambertDigits.Additive.Model
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The normalized actual seven-loss mean, with all original initial classes
and the exact unchanged number of phase cells. -/
def coloredLowerLossMean (w : ℕ → ℕ) (g P k Q C Csmall cap cutoff : ℕ)
    (upper : ℝ) (ds T primes : Finset ℕ) (hC : ∀ p ∈ primes, w p ≤ C)
    (x₀ ell : ℕ) (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (read : Fin Q → ℕ → Prop) : ℝ :=
  ((1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
    ∑ t : Offset T,
      (coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a.val b (read a) nz t : ℝ))) /
    (phaseCellCount ds x₀ ell g : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The normalized actual four-loss upper mean, with the same original
classes and phase-cell denominator as the real field intensity. -/
def coloredUpperLossMean (w : ℕ → ℕ) (g P k Q C cap cutoff : ℕ)
    (upper : ℝ) (ds T primes : Finset ℕ) (hC : ∀ p ∈ primes, w p ≤ C)
    (x₀ ell L : ℕ) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a) : ℝ :=
  ((1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
    ∑ t : Offset T,
      (coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a.val nz t : ℝ))) /
    (phaseCellCount ds x₀ ell g : ℝ)

private theorem uniformPhaseCountMean (w : ℕ → ℕ) (g P k Q : ℕ)
    (ds : Finset ℕ) (x₀ ell : ℕ) (b : Fin g) :
    (1 / (Q : ℝ)) * ∑ a : Fin Q,
      ((centralPhaseIncidences w g P k ds x₀ ell a.val b).card : ℝ) =
      residueAverage Q (fun a => ((centralPhaseIncidences w g P k ds x₀ ell a b).card : ℝ)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun a => ((centralPhaseIncidences w g P k ds x₀ ell a b).card : ℝ))]
  unfold residueAverage
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true phase-field intensity has the central period mean as its lower
bound, up to exactly its seven actual normalized incidence losses. -/
theorem coloredPhaseIntensityLower {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ)
    (hQ : 0 < Q) (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀)
    (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (read : Fin Q → ℕ → Prop)
    (hL : ell - x₀ ≤ L) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hmargin : (C + Csmall) * cap ≤ x₀)
    (hcover : ∀ a : Fin Q, ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a.val b,
      sourceShift dj.1 a.val dj.2 ∈ T) :
    periodicCentralIntensity w g P k Q ds x₀ ell b ≤
      (coloredPhaseField w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).b +
      coloredLowerLossMean w g P k Q C Csmall cap cutoff upper ds T primes hC x₀ ell b K read := by
  have hmean (a : Fin Q) := coloredLowerMeanBalance hw g P k Q C Csmall cap cutoff upper ds T primes hC
    x₀ ell L a b (read a) (K a) hQ.ne' hL hpos hdQ hperiod honly hupper hwindow hmargin (hcover a)
  have hsum := sum_le_sum (s := (univ : Finset (Fin Q))) (fun a _ => hmean a)
  have havg := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Q : ℝ))
  rw [sum_add_distrib, mul_add, uniformPhaseCountMean] at havg
  have hdiv := div_le_div_of_nonneg_right havg (Nat.cast_nonneg (phaseCellCount ds x₀ ell g))
  rw [add_div] at hdiv
  simp_rw [Nat.cast_sum] at hdiv
  rw [← coloredPhaseIntensityEq w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read] at hdiv
  exact hdiv

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true phase-field intensity is bounded above by the exact original
full-source phase mean and its four actual normalized incidence losses. -/
theorem coloredPhaseIntensityUpper {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ)
    (hQ : 0 < Q) (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀)
    (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (read : Fin Q → ℕ → Prop)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hcover : ∀ a : Fin Q, ∀ dj ∈ incidences ds L, sourceShift dj.1 a.val dj.2 ∈ T) :
    (coloredPhaseField w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).b ≤
      ((ds.card : ℝ) * L * periodicPhaseDensity w g P k b) / (phaseCellCount ds x₀ ell g : ℝ) +
      coloredUpperLossMean w g P k Q C cap cutoff upper ds T primes hC x₀ ell L K := by
  have hmean (a : Fin Q) := coloredUpperMeanBalance hw g P k Q C cap cutoff upper ds T primes hC
    x₀ ell L a b (read a) (K a) hQ.ne' hpos hdQ hperiod honly hupper hwindow (hcover a)
  have hsum := sum_le_sum (s := (univ : Finset (Fin Q))) (fun a _ => hmean a)
  have havg := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Q : ℝ))
  rw [sum_add_distrib, mul_add, uniformPhaseCountMean,
    centralPhaseIncidenceMean w P k 0 L hg hQ ds hpos hdQ hperiod b] at havg
  simp only [Nat.sub_zero] at havg
  have hdiv := div_le_div_of_nonneg_right havg (Nat.cast_nonneg (phaseCellCount ds x₀ ell g))
  rw [add_div] at hdiv
  simp_rw [Nat.cast_sum] at hdiv
  rw [← coloredPhaseIntensityEq w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read] at hdiv
  exact hdiv

end LambertDigits.Additive
