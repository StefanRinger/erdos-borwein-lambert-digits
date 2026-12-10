import LambertDigits.Additive.ColoredPhaseLanding

/-! # Upper phase intensity from the actual full positive source fibers

The reference convolution is used elsewhere for atoms and entropy. These
finite inequalities concern the actual coupling and hence the actual
intensity `ReadField.b`.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual fixed-cutoff wild sources in the entire positive offset fiber. -/
def coloredFullWildSources (P k : ℕ) (ds : Finset ℕ) (L a n t : ℕ) : Finset (ℕ × ℕ) :=
  (shiftIncidences ds L a t).filter fun dj =>
    LambertDigits.Binary.badType P k (coverIndex dj.1 n + dj.2)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual thin-prime exceptions in the entire positive offset fiber. -/
def coloredFullThinSources (w : ℕ → ℕ) (g P : ℕ)
    (ds : Finset ℕ) (L a n t : ℕ) : Finset (ℕ × ℕ) :=
  (shiftIncidences ds L a t).filter fun dj =>
    exceptionalPrimeSource w g P (coverIndex dj.1 n + dj.2)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full positive source-phase fiber is the already counted central fiber
with zero margin. -/
theorem memFullPhaseFiber (w : ℕ → ℕ) (g P k : ℕ)
    (ds : Finset ℕ) (L a t : ℕ) (b : Fin g) (dj : ℕ × ℕ) :
    dj ∈ centralPhaseFiber w g P k ds 0 L a t b ↔
      dj ∈ shiftIncidences ds L a t ∧
        periodicShiftResidue w g P k (coverIndex dj.1 a + dj.2) = b.val := by
  simp only [centralPhaseFiber, centralPhaseIncidences, cells, shiftIncidences,
    incidences, mem_filter, mem_product, mem_Ioc, mem_Icc, Nat.sub_zero]
  have hj : 0 < dj.2 ↔ 1 ≤ dj.2 := by omega
  rw [hj]
  tauto

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
On the actual arithmetic comparison event, every model phase target is the
image of a genuine source of that phase or of an explicitly exceptional source. -/
theorem coloredModelTargetsSourceCover {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T)
    (hQ : Q ≠ 0) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hgood : coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val)
    (hmatch : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2) :
    coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t ⊆
      ((centralPhaseFiber w g P k ds 0 L a t.val b ∪
        coloredFullWildSources P k ds L a nz.1 t.val) ∪
        coloredFullThinSources w g P ds L a nz.1 t.val).image
        (coloredLanding w Q a t.val
          (collapseColors C T nz.2 t + cappedWeightedPrimeRest w C cap upper nz.1 t.val)) := by
  rintro ⟨d, x⟩ hdx
  have htarget := mem_filter.mp hdx
  rcases mem_raw_target_list_iff.mp htarget.1 with
    ⟨hread, hd, hx₀, hxell, j, hj, hjL, ht, hx⟩
  have hinc : (d, j) ∈ shiftIncidences ds L a t.val :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hd, mem_Icc.mpr ⟨hj, hjL⟩⟩, ht⟩
  apply mem_image.mpr
  refine ⟨(d, j), ?_, ?_⟩
  · by_cases hwild : LambertDigits.Binary.badType P k (coverIndex d nz.1 + j)
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hinc, hwild⟩))))
    · by_cases hthin : exceptionalPrimeSource w g P (coverIndex d nz.1 + j)
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hinc, hthin⟩))
      · have hsource := coloredModelSourceValue hw C cap Q cutoff a d j upper T primes nz t
          hQ (hpos d hd) hj (hdQ d hd) hna ht honly hupper hwindow hgood hmatch
        have hphase := coloredLandingPhase hw g P k Q a nz.1 d j t.val
          (collapseColors C T nz.2 t + cappedWeightedPrimeRest w C cap upper nz.1 t.val)
          (hpos d hd) hj (hdQ d hd) (hperiod d hd) hna hsource ⟨hwild, hthin⟩
        have hcell := (memPhaseCells ds x₀ ell a g b d x).mp htarget.2
        have hb : periodicShiftResidue w g P k (coverIndex d a + j) = b.val := by
          rw [hx] at hcell
          exact hphase.symm.trans hcell.2.2.2
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
          ((memFullPhaseFiber w g P k ds L a t.val b (d, j)).mpr ⟨hinc, hb⟩))))
  · exact Prod.ext rfl hx.symm

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual model phase count is bounded by the full positive phase source
count and its actual wild/thin incidence errors. -/
theorem coloredModelTargetsCardLeSources {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T)
    (hQ : Q ≠ 0) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hgood : coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val)
    (hmatch : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2) :
    (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t).card ≤
      (centralPhaseFiber w g P k ds 0 L a t.val b).card +
      (coloredFullWildSources P k ds L a nz.1 t.val).card +
      (coloredFullThinSources w g P ds L a nz.1 t.val).card := by
  have hcover := coloredModelTargetsSourceCover hw g P k Q C cap cutoff upper ds T primes
    x₀ ell L a b read nz t hQ hpos hdQ hperiod hna honly hupper hwindow hgood hmatch
  exact ((card_le_card hcover).trans card_image_le).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual upper-intensity losses: local wild/thin sources and the common
arithmetic/coupling failures, each charged to its real positive source fiber. -/
def coloredUpperOffsetLoss (w : ℕ → ℕ) (g P k Q C cap cutoff : ℕ) (upper : ℝ)
    (ds T primes : Finset ℕ) (L a : ℕ)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T) : ℕ :=
  (coloredFullWildSources P k ds L a nz.1 t.val).card +
  (coloredFullThinSources w g P ds L a nz.1 t.val).card +
  (if coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val then 0
   else (shiftIncidences ds L a t.val).card) +
  (if weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2 then 0
   else (shiftIncidences ds L a t.val).card)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual model phase count has its full-source upper bound with every
local good-event hypothesis replaced by the corresponding concrete loss. -/
theorem coloredModelTargetsUpper {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T)
    (hQ : Q ≠ 0) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0) :
    (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t).card ≤
      (centralPhaseFiber w g P k ds 0 L a t.val b).card +
      coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a nz t := by
  have hfull :
      (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t).card ≤
        (shiftIncidences ds L a t.val).card := by
    apply (coloredPhaseTargetsCardLe w ds x₀ ell L Q a g b read t.val _).trans
    unfold listsMultiplicity
    split_ifs <;> omega
  by_cases hgood : coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val
  <;> by_cases hmatch : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2
  all_goals
    simp only [coloredUpperOffsetLoss, hgood, hmatch, ite_true, ite_false, Nat.add_zero]
  all_goals first
    | have h := coloredModelTargetsCardLeSources hw g P k Q C cap cutoff upper ds T primes
        x₀ ell L a b read nz t hQ hpos hdQ hperiod hna honly hupper hwindow hgood hmatch
      omega
    | omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The original positive source fibers exactly partition every incidence-level
predicate over a complete offset set. -/
theorem fullSourceFiberFilteredSum (ds T : Finset ℕ) (L a : ℕ)
    (E : ℕ × ℕ → Prop)
    (hcover : ∀ dj ∈ incidences ds L, sourceShift dj.1 a dj.2 ∈ T) :
    (∑ t : Offset T, ((shiftIncidences ds L a t.val).filter E).card) =
      ((incidences ds L).filter E).card := by
  have hsum := card_eq_sum_card_fiberwise
    (s := (incidences ds L).filter E) (t := T) (f := fun dj => sourceShift dj.1 a dj.2)
    (fun dj hdj => hcover dj (mem_filter.mp hdj).1)
  rw [Finset.sum_coe_sort T (fun t => ((shiftIncidences ds L a t).filter E).card), hsum]
  apply sum_congr rfl
  intro t ht
  congr 1
  ext dj
  simp only [shiftIncidences, mem_filter]
  tauto

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full positive phase source fibers have their exact phase incidence sum. -/
theorem fullPhaseFiberSum (w : ℕ → ℕ) (g P k : ℕ)
    (ds T : Finset ℕ) (L a : ℕ) (b : Fin g)
    (hcover : ∀ dj ∈ incidences ds L, sourceShift dj.1 a dj.2 ∈ T) :
    (∑ t : Offset T, (centralPhaseFiber w g P k ds 0 L a t.val b).card) =
      (centralPhaseIncidences w g P k ds 0 L a b).card := by
  let E : ℕ × ℕ → Prop := fun dj =>
    periodicShiftResidue w g P k (coverIndex dj.1 a + dj.2) = b.val
  letI : DecidablePred E := Classical.decPred E
  calc
    _ = ∑ t : Offset T, ((shiftIncidences ds L a t.val).filter E).card := by
      apply sum_congr rfl
      intro t ht
      congr 1
      ext dj
      simpa only [mem_filter, E] using memFullPhaseFiber w g P k ds L a t.val b dj
    _ = ((incidences ds L).filter E).card := by
      simpa only [E] using fullSourceFiberFilteredSum ds T L a E hcover
    _ = _ := by
      congr 1
      ext dj
      simp only [centralPhaseIncidences, cells, incidences, mem_filter, mem_product,
        mem_Ioc, mem_Icc, Nat.sub_zero, E]
      have hj : 0 < dj.2 ↔ 1 ≤ dj.2 := by omega
      rw [hj]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Summed wild errors are exactly the actual full positive wild incidences. -/
theorem coloredFullWildSourcesSum (P k : ℕ) (ds T : Finset ℕ) (L a n : ℕ)
    (hcover : ∀ dj ∈ incidences ds L, sourceShift dj.1 a dj.2 ∈ T) :
    (∑ t : Offset T, (coloredFullWildSources P k ds L a n t.val).card) =
      ((incidences ds L).filter fun dj => LambertDigits.Binary.badType P k
        (coverIndex dj.1 n + dj.2)).card :=
  fullSourceFiberFilteredSum ds T L a _ hcover

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Summed thin-prime errors are exactly the actual full positive exceptional
incidences, with no union factor from the number of offsets. -/
theorem coloredFullThinSourcesSum (w : ℕ → ℕ) (g P : ℕ)
    (ds T : Finset ℕ) (L a n : ℕ)
    (hcover : ∀ dj ∈ incidences ds L, sourceShift dj.1 a dj.2 ∈ T) :
    (∑ t : Offset T, (coloredFullThinSources w g P ds L a n t.val).card) =
      ((incidences ds L).filter fun dj => exceptionalPrimeSource w g P
        (coverIndex dj.1 n + dj.2)).card :=
  fullSourceFiberFilteredSum ds T L a _ hcover

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full-vector coupling failure costs at most one full incidence budget
after the exact fiber sum, independently of the size of the offset set. -/
theorem coloredFullCouplingLossSum (w : ℕ → ℕ) (C : ℕ)
    (ds T primes : Finset ℕ) (L a : ℕ)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ))
    (hcover : ∀ dj ∈ incidences ds L, sourceShift dj.1 a dj.2 ∈ T) :
    (∑ t : Offset T,
      if weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2 then 0
      else (shiftIncidences ds L a t.val).card) =
      if weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2 then 0
      else ds.card * L := by
  by_cases hmatch : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2
  · simp only [hmatch, ite_true, sum_const_zero]
  · simp only [hmatch, ite_false]
    simpa only [filter_true, card_incidences] using
      fullSourceFiberFilteredSum ds T L a (fun _ => True) hcover

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The complete actual phase-target intensity has its finite full-source upper
balance with the four concrete incidence/error losses. -/
theorem coloredPhaseIncidenceUpper {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ))
    (hQ : Q ≠ 0) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hcover : ∀ dj ∈ incidences ds L, sourceShift dj.1 a dj.2 ∈ T) :
    (∑ t : Offset T,
      (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t).card) ≤
      (centralPhaseIncidences w g P k ds 0 L a b).card +
      ∑ t : Offset T, coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a nz t := by
  rw [← fullPhaseFiberSum w g P k ds T L a b hcover, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  exact coloredModelTargetsUpper hw g P k Q C cap cutoff upper ds T primes
    x₀ ell L a b read nz t hQ hpos hdQ hperiod hna honly hupper hwindow

end LambertDigits.Additive
