import LambertDigits.Additive.ColoredWildPhaseLists
import LambertDigits.Additive.ColoredPhaseWildSource
import LambertDigits.Additive.ColoredPhaseLosses

/-! # The actual central landing after the fixed incidence-wise wild filter

The extra filter cuts remain independent of the fixed phase-approximation
cuts. A discarded incidence is charged as a source incidence before any
pair statistic is formed.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal central source loss at the separately fixed wild-filter cuts. -/
def coloredExtraWildPhaseLoss (w : ℕ → ℕ) (g P k P₁ k₁ : ℕ)
    (ds : Finset ℕ) (x₀ ell a n t : ℕ) (b : Fin g) : ℕ :=
  ((centralPhaseFiber w g P k ds x₀ ell a t b).filter
    (fun dj => LambertDigits.Binary.badType P₁ k₁ (coverIndex dj.1 n + dj.2))).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every genuinely nonwild good central source remains inside the fixed
filtered target list under its original affine landing. -/
theorem coloredWildCentralLandingSubset {w : ℕ → ℕ} (hw : additive w)
    (g P k P₁ k₁ Q Csmall cap : ℕ) (ds : Finset ℕ) (x₀ ell L a n t y : ℕ)
    (b : Fin g) (read : ℕ → Prop) (hread : read t)
    (hL : ell - x₀ ≤ L) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q n a) (hsize : y + Csmall * cap ≤ x₀)
    (hsource : ∀ dj ∈ coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a n t b,
      w (coverIndex dj.1 n + dj.2) = y + coloredSmallShift w Q a dj.1 t) :
    ((coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a n t b).filter
      (fun dj => ¬LambertDigits.Binary.badType P₁ k₁ (coverIndex dj.1 n + dj.2))).image
        (coloredLanding w Q a t y) ⊆
      coloredWildPhaseTargets w P₁ k₁ ds x₀ ell L Q a g b read t y := by
  intro dx hdx
  obtain ⟨dj, hdj, rfl⟩ := mem_image.mp hdx
  have hgood := (mem_filter.mp hdj).1
  have hnonwild := (mem_filter.mp hdj).2
  have hf := mem_filter.mp (mem_filter.mp hgood).1
  have hc := (memCentralPhaseIncidences w g P k ds x₀ ell a b dj.1 dj.2).mp hf.1
  apply mem_filter.mpr
  constructor
  · exact coloredGoodCentralFiberLandingSubset hw g P k Q Csmall cap ds x₀ ell L a n t y b read
      hread hL hpos hdQ hperiod hna hsize hsource (mem_image.mpr ⟨dj, hgood, rfl⟩)
  · exact coloredSmallQuotientNotWild (hpos dj.1 hc.1) (hdQ dj.1 hc.1) hna hf.2 hnonwild

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The good central fiber loses only its actual independently fixed wild-source
incidences when the pre-read filter is added. -/
theorem coloredGoodCentralCardLeWildTargets {w : ℕ → ℕ} (hw : additive w)
    (g P k P₁ k₁ Q Csmall cap : ℕ) (ds : Finset ℕ) (x₀ ell L a n t y : ℕ)
    (b : Fin g) (read : ℕ → Prop) (hread : read t)
    (hL : ell - x₀ ≤ L) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q n a) (hsize : y + Csmall * cap ≤ x₀)
    (hsource : ∀ dj ∈ coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a n t b,
      w (coverIndex dj.1 n + dj.2) = y + coloredSmallShift w Q a dj.1 t) :
    (coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a n t b).card ≤
      (coloredWildPhaseTargets w P₁ k₁ ds x₀ ell L Q a g b read t y).card +
      coloredExtraWildPhaseLoss w g P k P₁ k₁ ds x₀ ell a n t b := by
  let G := coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a n t b
  let E := fun dj : ℕ × ℕ => LambertDigits.Binary.badType P₁ k₁ (coverIndex dj.1 n + dj.2)
  have hpart := card_filter_add_card_filter_not (s := G) E
  have hbad : (G.filter E).card ≤ coloredExtraWildPhaseLoss w g P k P₁ k₁ ds x₀ ell a n t b := by
    apply card_le_card
    intro dj hdj
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hdj).1).1, (mem_filter.mp hdj).2⟩
  have hkeep : (G.filter (fun dj => ¬E dj)).card ≤
      (coloredWildPhaseTargets w P₁ k₁ ds x₀ ell L Q a g b read t y).card := by
    rw [← card_image_of_injective _ (coloredLandingInjective w Q a t y)]
    exact card_le_card (coloredWildCentralLandingSubset hw g P k P₁ k₁ Q Csmall cap ds
      x₀ ell L a n t y b read hread hL hpos hdQ hperiod hna hsize hsource)
  dsimp only [G] at hpart hbad hkeep
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual weighted model retains the central phase sources after the
fixed wild filter, up to their four literal per-source losses. -/
theorem centralPhaseFiberCardLeWildModelAndLosses {w : ℕ → ℕ} (hw : additive w)
    (g P k P₁ k₁ Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T)
    (hQ : Q ≠ 0) (hread : read t.val) (hL : ell - x₀ ≤ L)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hgood : coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val)
    (hmatch : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2)
    (hmargin : (C + Csmall) * cap ≤ x₀)
    (hpoisson : collapseColors C T nz.2 t ≤ x₀ - (C + Csmall) * cap) :
    (centralPhaseFiber w g P k ds x₀ ell a t.val b).card ≤
      (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a g b read nz t).card +
      coloredWildPhaseLoss w g P k ds x₀ ell a nz.1 t.val b +
      coloredThinPhaseLoss w g P k ds x₀ ell a nz.1 t.val b +
      coloredSmallValueLoss w g P k Q Csmall cap ds x₀ ell a t.val b +
      coloredExtraWildPhaseLoss w g P k P₁ k₁ ds x₀ ell a nz.1 t.val b := by
  have hrest : cappedWeightedPrimeRest w C cap upper nz.1 t.val ≤ C * cap := Nat.min_le_left _ _
  have hsize : collapseColors C T nz.2 t + cappedWeightedPrimeRest w C cap upper nz.1 t.val +
      Csmall * cap ≤ x₀ := by
    rw [Nat.add_mul] at hmargin hpoisson
    omega
  have hkeep := coloredGoodCentralCardLeWildTargets hw g P k P₁ k₁ Q Csmall cap ds
    x₀ ell L a nz.1 t.val
    (collapseColors C T nz.2 t + cappedWeightedPrimeRest w C cap upper nz.1 t.val)
    b read hread hL hpos hdQ hperiod hna hsize (by
      intro dj hdj
      have hf := mem_filter.mp (mem_filter.mp hdj).1
      have hc := (memCentralPhaseIncidences w g P k ds x₀ ell a b dj.1 dj.2).mp hf.1
      exact coloredModelSourceValue hw C cap Q cutoff a dj.1 dj.2 upper T primes nz t
        hQ (hpos dj.1 hc.1) (by omega) (hdQ dj.1 hc.1) hna hf.2 honly hupper hwindow hgood hmatch)
  have hsplit := centralPhaseFiberCardLeGoodAndLosses w g P k Q Csmall cap ds x₀ ell a nz.1 t.val b
  change (coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a nz.1 t.val b).card ≤
      (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a g b read nz t).card +
      coloredExtraWildPhaseLoss w g P k P₁ k₁ ds x₀ ell a nz.1 t.val b at hkeep
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The unconditional actual filtered landing balance retains the original
seven losses and its one explicitly counted extra fixed-cut wild loss. -/
theorem coloredWildOffsetBalance {w : ℕ → ℕ} (hw : additive w)
    (g P k P₁ k₁ Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T)
    (hQ : Q ≠ 0) (hL : ell - x₀ ≤ L) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hmargin : (C + Csmall) * cap ≤ x₀) :
    (centralPhaseFiber w g P k ds x₀ ell a t.val b).card ≤
      (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a g b read nz t).card +
      coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a b read nz t +
      coloredExtraWildPhaseLoss w g P k P₁ k₁ ds x₀ ell a nz.1 t.val b := by
  have hconditional := centralPhaseFiberCardLeWildModelAndLosses hw g P k P₁ k₁ Q C Csmall cap cutoff
    upper ds T primes x₀ ell L a b read nz t hQ
  by_cases hread : read t.val
  <;> by_cases hpoisson : collapseColors C T nz.2 t ≤ x₀ - (C + Csmall) * cap
  <;> by_cases hgood : coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val
  <;> by_cases hmatch : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2
  all_goals
    simp only [coloredOffsetLoss, coloredReadLoss, coloredPoissonLoss, coloredArithmeticLoss,
      coloredCouplingLoss, hread, hpoisson, hgood, hmatch, ite_true, ite_false, Nat.add_zero]
  all_goals first
    | have h := hconditional hread hL hpos hdQ hperiod hna honly hupper hwindow
        hgood hmatch hmargin hpoisson
      omega
    | omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full central phase family lands in the genuine wild-filtered lists,
with all losses still counted as incidences before any pair statistic. -/
theorem coloredWildCentralIncidenceBalance {w : ℕ → ℕ} (hw : additive w)
    (g P k P₁ k₁ Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ))
    (hQ : Q ≠ 0) (hL : ell - x₀ ≤ L) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hmargin : (C + Csmall) * cap ≤ x₀)
    (hcover : ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a b,
      sourceShift dj.1 a dj.2 ∈ T) :
    (centralPhaseIncidences w g P k ds x₀ ell a b).card ≤
      (∑ t : Offset T,
        (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a g b read nz t).card) +
      (∑ t : Offset T,
        coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a b read nz t) +
      ∑ t : Offset T, coloredExtraWildPhaseLoss w g P k P₁ k₁ ds x₀ ell a nz.1 t.val b := by
  rw [← centralPhaseFiberSumOverOffsets w g P k ds T x₀ ell a b hcover,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  exact coloredWildOffsetBalance hw g P k P₁ k₁ Q C Csmall cap cutoff upper ds T primes
    x₀ ell L a b read nz t hQ hL hpos hdQ hperiod hna honly hupper hwindow hmargin

end LambertDigits.Additive
