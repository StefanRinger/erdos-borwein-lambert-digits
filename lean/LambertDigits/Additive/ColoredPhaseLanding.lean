import LambertDigits.Additive.PhaseSourceMeans
import LambertDigits.Additive.ColoredPoissonBudget
import LambertDigits.Additive.ColoredSourceDecomposition

/-! # Actual weighted landings in the additive phase cells

The small part is the literal gcd with the common initial modulus. The
weighted Poisson vector and the arithmetic remainder remain on the same
coupling. Phase exceptions are recorded per source incidence.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual small-prime part fixed in the initial residue class. -/
def coloredSmallPart (Q a t : ℕ) : ℕ := Nat.gcd Q (a + t)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal additive contribution of the small source quotient. -/
def coloredSmallShift (w : ℕ → ℕ) (Q a d t : ℕ) : ℕ :=
  w (coloredSmallPart Q a t / d)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual affine landing of one incidence for a fixed read value. -/
def coloredLanding (w : ℕ → ℕ) (Q a t y : ℕ) (dj : ℕ × ℕ) : ℕ × ℕ :=
  (dj.1, dj.2 + y + coloredSmallShift w Q a dj.1 t)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The phase restriction of the existing genuine target list. -/
def coloredPhaseTargets (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L Q a g : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) :
    Finset (ℕ × ℕ) :=
  (rawTargetList ds x₀ ell L a (coloredSmallShift w Q a) read t y).filter
    (fun dx => dx ∈ phaseCells ds x₀ ell a g b)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual weighted colour landing, with that same source's capped remainder. -/
def coloredModelPhaseTargets (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q a g : ℕ) (b : Fin g)
    (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T) :
    Finset (ℕ × ℕ) :=
  coloredPhaseTargets w ds x₀ ell L Q a g b read t.val
    (collapseColors C T nz.2 t + cappedWeightedPrimeRest w C cap upper nz.1 t.val)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The precise local arithmetic comparison event at a single common offset. -/
def coloredArithmeticGood (w : ℕ → ℕ) (C cap Q P : ℕ) (upper : ℝ) (n t : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ≤ P → (n + t).factorization p ≤ Q.factorization p) ∧
  (∀ p : ℕ, p.Prime → P < p → ¬p ^ 2 ∣ n + t) ∧
  weightedLargePrimeCount w upper n t ≤ C * cap

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The two genuine source-phase exceptions, tested separately at each incidence. -/
def coloredSourcePhaseGood (w : ℕ → ℕ) (g P k n d j : ℕ) : Prop :=
  ¬LambertDigits.Binary.badType P k (coverIndex d n + j) ∧
    ¬exceptionalPrimeSource w g P (coverIndex d n + j)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The retained central source phase after its actual phase and small-value tests. -/
def coloredGoodCentralFiber (w : ℕ → ℕ) (g P k Q Csmall cap : ℕ)
    (ds : Finset ℕ) (x₀ ell a n t : ℕ) (b : Fin g) : Finset (ℕ × ℕ) :=
  (centralPhaseFiber w g P k ds x₀ ell a t b).filter fun dj =>
    coloredSourcePhaseGood w g P k n dj.1 dj.2 ∧
      coloredSmallShift w Q a dj.1 t ≤ Csmall * cap

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The central affine landing is injective, including across different dilations. -/
theorem coloredLandingInjective (w : ℕ → ℕ) (Q a t y : ℕ) :
    Function.Injective (coloredLanding w Q a t y) := by
  intro u v huv
  have hd := congrArg Prod.fst huv
  have hj := congrArg Prod.snd huv
  simp only [coloredLanding] at hd hj
  apply Prod.ext hd
  rw [hd] at hj
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every model target is one of the actual cells of the selected phase. -/
theorem coloredPhaseTargetsSubset (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L Q a g : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) :
    coloredPhaseTargets w ds x₀ ell L Q a g b read t y ⊆ phaseCells ds x₀ ell a g b := by
  intro dx hdx
  exact (mem_filter.mp hdx).2

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The phase restriction does not increase the actual number of read incidences. -/
theorem coloredPhaseTargetsCardLe (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L Q a g : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) :
    (coloredPhaseTargets w ds x₀ ell L Q a g b read t y).card ≤
      listsMultiplicity ds L a read t :=
  (card_filter_le _ _).trans (card_raw_target_list_le _ _ _ _ _ _ _ _ _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A common offset can hit at most one cell in any given word. -/
theorem coloredPhaseTargetsOneCell (w : ℕ → ℕ) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L Q a g : ℕ} {b : Fin g}
    {read : ℕ → Prop} {t y d x x' : ℕ}
    (hx : (d, x) ∈ coloredPhaseTargets w ds x₀ ell L Q a g b read t y)
    (hx' : (d, x') ∈ coloredPhaseTargets w ds x₀ ell L Q a g b read t y) :
    x = x' :=
  one_cell_per_word hpos (mem_filter.mp hx).1 (mem_filter.mp hx').1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A fixed phase cell and offset determine at most one weighted read value. -/
theorem coloredPhaseTargetsOneReadValue (w : ℕ → ℕ) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L Q a g : ℕ} {b : Fin g}
    {read : ℕ → Prop} {t y y' d x : ℕ}
    (hy : (d, x) ∈ coloredPhaseTargets w ds x₀ ell L Q a g b read t y)
    (hy' : (d, x) ∈ coloredPhaseTargets w ds x₀ ell L Q a g b read t y') :
    y = y' :=
  one_read_value_per_cell hpos (mem_filter.mp hy).1 (mem_filter.mp hy').1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact source-value identity gives the correct initial target phase outside
the two explicit source exceptions; no individual cell intensity is assumed. -/
theorem coloredLandingPhase {w : ℕ → ℕ} (hw : additive w)
    (g P k Q a n d j t y : ℕ) (hd : 0 < d) (hj : 0 < j) (hdQ : d ∣ Q)
    (hperiod : LambertDigits.Binary.typeModulus g P k ∣ Q / d) (hna : Nat.ModEq Q n a)
    (hsource : w (coverIndex d n + j) = y + coloredSmallShift w Q a d t)
    (hgood : coloredSourcePhaseGood w g P k n d j) :
    (coverIndex d a + (j + y + coloredSmallShift w Q a d t)) % g =
      periodicShiftResidue w g P k (coverIndex d a + j) := by
  have hgQ : g ∣ Q / d :=
    (show g ∣ LambertDigits.Binary.typeModulus g P k from dvd_mul_right g _).trans hperiod
  have hphase := (LambertDigits.Binary.FiniteEncoding.ceiling_source_modEq hd hdQ hna j).of_dvd hgQ
  calc
    _ = (coverIndex d a + j + w (coverIndex d n + j)) % g := by
      rw [hsource]
      congr 1
      omega
    _ = (coverIndex d n + j + w (coverIndex d n + j)) % g :=
      (hphase.add_right _).symm
    _ = periodicShiftResidue w g P k (coverIndex d n + j) :=
      shiftResidueAgreesOutsideExceptions hw g P k (by omega) hgood.1 hgood.2
    _ = periodicShiftResidue w g P k (coverIndex d a + j) :=
      periodicSourcePhaseRestoration w g P k j hd hdQ hperiod hna

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The good central sources land injectively inside the actual phase target list
once the literal arithmetic source identity is available. -/
theorem coloredGoodCentralFiberLandingSubset {w : ℕ → ℕ} (hw : additive w)
    (g P k Q Csmall cap : ℕ) (ds : Finset ℕ) (x₀ ell L a n t y : ℕ)
    (b : Fin g) (read : ℕ → Prop) (hread : read t)
    (hL : ell - x₀ ≤ L) (hpos : ∀ d ∈ ds, 0 < d)
    (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q n a) (hsize : y + Csmall * cap ≤ x₀)
    (hsource : ∀ dj ∈ coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a n t b,
      w (coverIndex dj.1 n + dj.2) = y + coloredSmallShift w Q a dj.1 t) :
    (coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a n t b).image
        (coloredLanding w Q a t y) ⊆
      coloredPhaseTargets w ds x₀ ell L Q a g b read t y := by
  intro dx hdx
  obtain ⟨dj, hdj, rfl⟩ := mem_image.mp hdx
  have hg := mem_filter.mp hdj
  have hf := mem_filter.mp hg.1
  have hc := (memCentralPhaseIncidences w g P k ds x₀ ell a b dj.1 dj.2).mp hf.1
  have hroom : y + coloredSmallShift w Q a dj.1 t ≤ x₀ :=
    (Nat.add_le_add_left hg.2.2 y).trans hsize
  have hlow : x₀ < dj.2 + y + coloredSmallShift w Q a dj.1 t := by omega
  have hhigh : dj.2 + y + coloredSmallShift w Q a dj.1 t ≤ ell := by omega
  have hphase :
      (coverIndex dj.1 a + (dj.2 + y + coloredSmallShift w Q a dj.1 t)) % g = b.val :=
    (coloredLandingPhase hw g P k Q a n dj.1 dj.2 t y (hpos dj.1 hc.1)
      (by omega) (hdQ dj.1 hc.1) (hperiod dj.1 hc.1) hna (hsource dj hdj) hg.2.1).trans hc.2.2.2
  apply mem_filter.mpr
  constructor
  · apply mem_raw_target_list_iff.mpr
    exact ⟨hread, hc.1, hlow, hhigh, dj.2, by omega, hc.2.2.1.trans hL, hf.2, rfl⟩
  · exact (memPhaseCells ds x₀ ell a g b dj.1
      (dj.2 + y + coloredSmallShift w Q a dj.1 t)).mpr ⟨hc.1, hlow, hhigh, hphase⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
No good central source is lost by the genuine affine landing map. -/
theorem coloredGoodCentralFiberCardLeOfSourceIdentity {w : ℕ → ℕ} (hw : additive w)
    (g P k Q Csmall cap : ℕ) (ds : Finset ℕ) (x₀ ell L a n t y : ℕ)
    (b : Fin g) (read : ℕ → Prop) (hread : read t)
    (hL : ell - x₀ ≤ L) (hpos : ∀ d ∈ ds, 0 < d)
    (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q n a) (hsize : y + Csmall * cap ≤ x₀)
    (hsource : ∀ dj ∈ coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a n t b,
      w (coverIndex dj.1 n + dj.2) = y + coloredSmallShift w Q a dj.1 t) :
    (coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a n t b).card ≤
      (coloredPhaseTargets w ds x₀ ell L Q a g b read t y).card := by
  rw [← card_image_of_injective _ (coloredLandingInjective w Q a t y)]
  exact card_le_card (coloredGoodCentralFiberLandingSubset hw g P k Q Csmall cap ds
    x₀ ell L a n t y b read hread hL hpos hdQ hperiod hna hsize hsource)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal central incidences lost to the fixed prime-power cutoff. -/
def coloredWildPhaseLoss (w : ℕ → ℕ) (g P k : ℕ) (ds : Finset ℕ)
    (x₀ ell a n t : ℕ) (b : Fin g) : ℕ :=
  ((centralPhaseFiber w g P k ds x₀ ell a t b).filter fun dj =>
    LambertDigits.Binary.badType P k (coverIndex dj.1 n + dj.2)).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual thin-prime exceptions counted per incidence, not per offset union. -/
def coloredThinPhaseLoss (w : ℕ → ℕ) (g P k : ℕ) (ds : Finset ℕ)
    (x₀ ell a n t : ℕ) (b : Fin g) : ℕ :=
  ((centralPhaseFiber w g P k ds x₀ ell a t b).filter fun dj =>
    exceptionalPrimeSource w g P (coverIndex dj.1 n + dj.2)).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual failure of the small source-value bound. -/
def coloredSmallValueLoss (w : ℕ → ℕ) (g P k Q Csmall cap : ℕ)
    (ds : Finset ℕ) (x₀ ell a t : ℕ) (b : Fin g) : ℕ :=
  ((centralPhaseFiber w g P k ds x₀ ell a t b).filter fun dj =>
    Csmall * cap < coloredSmallShift w Q a dj.1 t).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The loss from the good central fiber is charged to its three actual local
source tests, with no union over the full growing offset set. -/
theorem centralPhaseFiberCardLeGoodAndLosses (w : ℕ → ℕ)
    (g P k Q Csmall cap : ℕ) (ds : Finset ℕ) (x₀ ell a n t : ℕ) (b : Fin g) :
    (centralPhaseFiber w g P k ds x₀ ell a t b).card ≤
      (coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a n t b).card +
        coloredWildPhaseLoss w g P k ds x₀ ell a n t b +
        coloredThinPhaseLoss w g P k ds x₀ ell a n t b +
        coloredSmallValueLoss w g P k Q Csmall cap ds x₀ ell a t b := by
  unfold coloredGoodCentralFiber coloredWildPhaseLoss coloredThinPhaseLoss coloredSmallValueLoss
  simp only [card_eq_sum_ones, sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro dj hdj
  by_cases hwild : LambertDigits.Binary.badType P k (coverIndex dj.1 n + dj.2)
  <;> by_cases hthin : exceptionalPrimeSource w g P (coverIndex dj.1 n + dj.2)
  <;> by_cases hsmall : coloredSmallShift w Q a dj.1 t ≤ Csmall * cap
  <;> simp [coloredSourcePhaseGood, hwild, hthin, hsmall, not_lt_of_ge, lt_of_not_ge]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
On the actual arithmetic good event and the one common coupling comparison,
the read value is exactly the original source's additive shift. -/
theorem coloredModelSourceValue {w : ℕ → ℕ} (hw : additive w)
    (C cap Q cutoff a d j : ℕ) (upper : ℝ) (T primes : Finset ℕ)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T)
    (hQ : Q ≠ 0) (hd : 0 < d) (hj : 0 < j) (hdQ : d ∣ Q)
    (hna : Nat.ModEq Q nz.1 a) (ht : sourceShift d a j = t.val)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hgood : coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val)
    (hmatch : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2) :
    w (coverIndex d nz.1 + j) = collapseColors C T nz.2 t +
      cappedWeightedPrimeRest w C cap upper nz.1 t.val + coloredSmallShift w Q a d t.val := by
  have h := coloredSourceDecomposition hw C cap Q cutoff nz.1 a d j upper T primes t
    hQ hd hj hdQ hna ht honly hgood.1 hgood.2.1 hupper hwindow hgood.2.2
  rw [congrFun hmatch t] at h
  simpa only [coloredSmallShift, coloredSmallPart, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every good central source injects into a genuine coloured model phase target
under the explicit arithmetic, coupling and Poisson-size events. -/
theorem coloredGoodCentralFiberCardLeModel {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T)
    (hQ : Q ≠ 0) (hread : read t.val) (hL : ell - x₀ ≤ L)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hgood : coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val)
    (hmatch : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2)
    (hmargin : (C + Csmall) * cap ≤ x₀)
    (hpoisson : collapseColors C T nz.2 t ≤ x₀ - (C + Csmall) * cap) :
    (coloredGoodCentralFiber w g P k Q Csmall cap ds x₀ ell a nz.1 t.val b).card ≤
      (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t).card := by
  have hrest : cappedWeightedPrimeRest w C cap upper nz.1 t.val ≤ C * cap :=
    Nat.min_le_left _ _
  have hsize : collapseColors C T nz.2 t + cappedWeightedPrimeRest w C cap upper nz.1 t.val +
      Csmall * cap ≤ x₀ := by
    rw [Nat.add_mul] at hmargin hpoisson
    omega
  apply coloredGoodCentralFiberCardLeOfSourceIdentity hw g P k Q Csmall cap ds
    x₀ ell L a nz.1 t.val
    (collapseColors C T nz.2 t + cappedWeightedPrimeRest w C cap upper nz.1 t.val)
    b read hread hL hpos hdQ hperiod hna hsize
  intro dj hdj
  have hf := mem_filter.mp (mem_filter.mp hdj).1
  have hc := (memCentralPhaseIncidences w g P k ds x₀ ell a b dj.1 dj.2).mp hf.1
  exact coloredModelSourceValue hw C cap Q cutoff a dj.1 dj.2 upper T primes nz t
    hQ (hpos dj.1 hc.1) (by omega) (hdQ dj.1 hc.1) hna hf.2
    honly hupper hwindow hgood hmatch

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual central phase fiber is bounded by the actual model targets plus
its three explicitly counted local source losses. -/
theorem centralPhaseFiberCardLeModelAndLosses {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T)
    (hQ : Q ≠ 0) (hread : read t.val) (hL : ell - x₀ ≤ L)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hgood : coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val)
    (hmatch : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2)
    (hmargin : (C + Csmall) * cap ≤ x₀)
    (hpoisson : collapseColors C T nz.2 t ≤ x₀ - (C + Csmall) * cap) :
    (centralPhaseFiber w g P k ds x₀ ell a t.val b).card ≤
      (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t).card +
        coloredWildPhaseLoss w g P k ds x₀ ell a nz.1 t.val b +
        coloredThinPhaseLoss w g P k ds x₀ ell a nz.1 t.val b +
        coloredSmallValueLoss w g P k Q Csmall cap ds x₀ ell a t.val b := by
  have hcount := centralPhaseFiberCardLeGoodAndLosses w g P k Q Csmall cap ds
    x₀ ell a nz.1 t.val b
  have hland := coloredGoodCentralFiberCardLeModel hw g P k Q C Csmall cap cutoff upper
    ds T primes x₀ ell L a b read nz t hQ hread hL hpos hdQ hperiod hna honly
    hupper hwindow hgood hmatch hmargin hpoisson
  omega

end LambertDigits.Additive
