import LambertDigits.Additive.ColoredPhaseLanding

/-! # The finite incidence loss balance for actual coloured phase landings

Every term below counts the actual incidences affected by its named event.
In particular, source phase errors are summed per incidence and the one
common coupling error is charged only once after the fiber sum.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
An unread offset loses exactly its original central phase fiber. -/
def coloredReadLoss (w : ℕ → ℕ) (g P k : ℕ) (ds : Finset ℕ)
    (x₀ ell a t : ℕ) (b : Fin g) (read : ℕ → Prop) : ℕ :=
  if read t then 0 else (centralPhaseFiber w g P k ds x₀ ell a t b).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual weighted Poisson-height failure is charged to its central fiber. -/
def coloredPoissonLoss (w : ℕ → ℕ) (g P k C Csmall cap : ℕ) (ds T : Finset ℕ)
    (x₀ ell a : ℕ) (b : Fin g) (nz : ℕ × (Offset T × Fin (C + 1) → ℕ))
    (t : Offset T) : ℕ :=
  if collapseColors C T nz.2 t ≤ x₀ - (C + Csmall) * cap then 0
  else (centralPhaseFiber w g P k ds x₀ ell a t.val b).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Small saturation, a large square or a real tail-cap failure at this offset
is charged to its actual central fiber. -/
def coloredArithmeticLoss (w : ℕ → ℕ) (g P k Q C cap cutoff : ℕ) (upper : ℝ)
    (ds : Finset ℕ) (x₀ ell a n t : ℕ) (b : Fin g) : ℕ :=
  if coloredArithmeticGood w C cap Q cutoff upper n t then 0
  else (centralPhaseFiber w g P k ds x₀ ell a t b).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The single full-vector coupling failure, charged by the local fiber size. -/
def coloredCouplingLoss (w : ℕ → ℕ) (g P k C : ℕ) (ds T primes : Finset ℕ)
    (x₀ ell a : ℕ) (b : Fin g) (nz : ℕ × (Offset T × Fin (C + 1) → ℕ))
    (t : Offset T) : ℕ :=
  if weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2 then 0
  else (centralPhaseFiber w g P k ds x₀ ell a t.val b).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The seven explicitly counted losses at one actual offset. -/
def coloredOffsetLoss (w : ℕ → ℕ) (g P k Q C Csmall cap cutoff : ℕ)
    (upper : ℝ) (ds T primes : Finset ℕ) (x₀ ell a : ℕ)
    (b : Fin g) (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C + 1) → ℕ))
    (t : Offset T) : ℕ :=
  coloredWildPhaseLoss w g P k ds x₀ ell a nz.1 t.val b +
  coloredThinPhaseLoss w g P k ds x₀ ell a nz.1 t.val b +
  coloredSmallValueLoss w g P k Q Csmall cap ds x₀ ell a t.val b +
  coloredReadLoss w g P k ds x₀ ell a t.val b read +
  coloredPoissonLoss w g P k C Csmall cap ds T x₀ ell a b nz t +
  coloredArithmeticLoss w g P k Q C cap cutoff upper ds x₀ ell a nz.1 t.val b +
  coloredCouplingLoss w g P k C ds T primes x₀ ell a b nz t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Filtered central fibers sum exactly to the actual filtered source-incidence
set over any complete finite offset set. -/
theorem centralPhaseFilteredFiberSum (w : ℕ → ℕ) (g P k : ℕ)
    (ds T : Finset ℕ) (x₀ ell a : ℕ) (b : Fin g) (E : ℕ × ℕ → Prop)
    (hcover : ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a b,
      sourceShift dj.1 a dj.2 ∈ T) :
    (∑ t : Offset T,
      ((centralPhaseFiber w g P k ds x₀ ell a t.val b).filter E).card) =
      ((centralPhaseIncidences w g P k ds x₀ ell a b).filter E).card := by
  have hsum := card_eq_sum_card_fiberwise
    (s := (centralPhaseIncidences w g P k ds x₀ ell a b).filter E)
    (t := T) (f := fun dj => sourceShift dj.1 a dj.2)
    (fun dj hdj => hcover dj (mem_filter.mp hdj).1)
  rw [Finset.sum_coe_sort T
    (fun t => ((centralPhaseFiber w g P k ds x₀ ell a t b).filter E).card)]
  rw [hsum]
  apply sum_congr rfl
  intro t ht
  congr 1
  ext dj
  simp only [centralPhaseFiber, mem_filter]
  tauto

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual common offset set partitions all central source incidences. -/
theorem centralPhaseFiberSumOverOffsets (w : ℕ → ℕ) (g P k : ℕ)
    (ds T : Finset ℕ) (x₀ ell a : ℕ) (b : Fin g)
    (hcover : ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a b,
      sourceShift dj.1 a dj.2 ∈ T) :
    (∑ t : Offset T, (centralPhaseFiber w g P k ds x₀ ell a t.val b).card) =
      (centralPhaseIncidences w g P k ds x₀ ell a b).card := by
  simpa only [filter_true] using
    centralPhaseFilteredFiberSum w g P k ds T x₀ ell a b (fun _ => True) hcover

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The thin-prime loss is exactly a count of the actual exceptional incidences,
without a union over all offsets. -/
theorem coloredThinPhaseLossSum (w : ℕ → ℕ) (g P k : ℕ)
    (ds T : Finset ℕ) (x₀ ell a n : ℕ) (b : Fin g)
    (hcover : ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a b,
      sourceShift dj.1 a dj.2 ∈ T) :
    (∑ t : Offset T, coloredThinPhaseLoss w g P k ds x₀ ell a n t.val b) =
      ((centralPhaseIncidences w g P k ds x₀ ell a b).filter fun dj =>
        exceptionalPrimeSource w g P (coverIndex dj.1 n + dj.2)).card :=
  centralPhaseFilteredFiberSum w g P k ds T x₀ ell a b _ hcover

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The fixed wild-source loss is exactly the corresponding incidence count. -/
theorem coloredWildPhaseLossSum (w : ℕ → ℕ) (g P k : ℕ)
    (ds T : Finset ℕ) (x₀ ell a n : ℕ) (b : Fin g)
    (hcover : ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a b,
      sourceShift dj.1 a dj.2 ∈ T) :
    (∑ t : Offset T, coloredWildPhaseLoss w g P k ds x₀ ell a n t.val b) =
      ((centralPhaseIncidences w g P k ds x₀ ell a b).filter fun dj =>
        LambertDigits.Binary.badType P k (coverIndex dj.1 n + dj.2)).card :=
  centralPhaseFilteredFiberSum w g P k ds T x₀ ell a b _ hcover

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
After summing fibers, the full-vector coupling error is charged once against
the complete central incidence count, with no offset-cardinality factor. -/
theorem coloredCouplingLossSum (w : ℕ → ℕ) (g P k C : ℕ)
    (ds T primes : Finset ℕ) (x₀ ell a : ℕ) (b : Fin g)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ))
    (hcover : ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a b,
      sourceShift dj.1 a dj.2 ∈ T) :
    (∑ t : Offset T, coloredCouplingLoss w g P k C ds T primes x₀ ell a b nz t) =
      if weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2 then 0
      else (centralPhaseIncidences w g P k ds x₀ ell a b).card := by
  by_cases hmatch : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2
  · simp only [coloredCouplingLoss, hmatch, ite_true, sum_const_zero]
  · simp only [coloredCouplingLoss, hmatch, ite_false]
    exact centralPhaseFiberSumOverOffsets w g P k ds T x₀ ell a b hcover

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every central fiber is accounted for by its genuine model targets and the
seven explicit local/event losses; no good event is left as a hypothesis. -/
theorem coloredOffsetBalance {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T)
    (hQ : Q ≠ 0) (hL : ell - x₀ ≤ L)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hmargin : (C + Csmall) * cap ≤ x₀) :
    (centralPhaseFiber w g P k ds x₀ ell a t.val b).card ≤
      (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t).card +
      coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a b read nz t := by
  have hconditional := centralPhaseFiberCardLeModelAndLosses hw g P k Q C Csmall cap cutoff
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
The full finite central phase incidence balance after summing the actual
offset fibers. All losses remain concrete incidence/event counts. -/
theorem coloredCentralIncidenceBalance {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ))
    (hQ : Q ≠ 0) (hL : ell - x₀ ≤ L)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hmargin : (C + Csmall) * cap ≤ x₀)
    (hcover : ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a b,
      sourceShift dj.1 a dj.2 ∈ T) :
    (centralPhaseIncidences w g P k ds x₀ ell a b).card ≤
      (∑ t : Offset T,
        (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t).card) +
      ∑ t : Offset T,
        coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a b read nz t := by
  rw [← centralPhaseFiberSumOverOffsets w g P k ds T x₀ ell a b hcover, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  exact coloredOffsetBalance hw g P k Q C Csmall cap cutoff upper ds T primes
    x₀ ell L a b read nz t hQ hL hpos hdQ hperiod hna honly hupper hwindow hmargin

end LambertDigits.Additive
