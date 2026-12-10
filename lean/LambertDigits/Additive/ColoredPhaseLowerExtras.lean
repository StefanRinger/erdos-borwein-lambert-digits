import LambertDigits.Additive.ColoredPhaseUpperErrors
import LambertDigits.Additive.ActiveSmallValueLoss
import LambertDigits.Additive.ActiveReadNormalization
import LambertDigits.Additive.ActiveColoredTail

/-! # The three additional genuine lower phase-intensity losses -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The lower phase loss differs from the already controlled upper loss only
by its actual small-value, read-mask and weighted-Poisson boundary losses. -/
theorem coloredLowerOffsetLossLeUpper (w : ℕ → ℕ)
    (g P k Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T)
    (hL : ell - x₀ ≤ L) :
    coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a b read nz t ≤
      coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a nz t +
      coloredSmallValueLoss w g P k Q Csmall cap ds x₀ ell a t.val b +
      coloredReadLoss w g P k ds x₀ ell a t.val b read +
      coloredPoissonLoss w g P k C Csmall cap ds T x₀ ell a b nz t := by
  have hsub := Active.centralPhaseFiberSubsetFull w g P k ds x₀ ell L a t.val b hL
  have hcard := card_le_card hsub
  have hwild : coloredWildPhaseLoss w g P k ds x₀ ell a nz.1 t.val b ≤
      (coloredFullWildSources P k ds L a nz.1 t.val).card := by
    apply card_le_card
    intro dj hdj
    exact mem_filter.mpr ⟨hsub (mem_filter.mp hdj).1, (mem_filter.mp hdj).2⟩
  have hthin : coloredThinPhaseLoss w g P k ds x₀ ell a nz.1 t.val b ≤
      (coloredFullThinSources w g P ds L a nz.1 t.val).card := by
    apply card_le_card
    intro dj hdj
    exact mem_filter.mpr ⟨hsub (mem_filter.mp hdj).1, (mem_filter.mp hdj).2⟩
  have harith : coloredArithmeticLoss w g P k Q C cap cutoff upper ds x₀ ell a nz.1 t.val b ≤
      if coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val then 0
      else (shiftIncidences ds L a t.val).card := by
    unfold coloredArithmeticLoss
    split_ifs <;> omega
  have hcouple : coloredCouplingLoss w g P k C ds T primes x₀ ell a b nz t ≤
      if weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2 then 0
      else (shiftIncidences ds L a t.val).card := by
    unfold coloredCouplingLoss
    split_ifs <;> omega
  unfold coloredOffsetLoss coloredUpperOffsetLoss
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The complete lower loss has the same common upper error plus its three
additional literal summed incidence losses. -/
theorem coloredLowerLossSumLeUpper (w : ℕ → ℕ)
    (g P k Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (hL : ell - x₀ ≤ L) :
    (∑ t : Offset T,
      coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a b read nz t) ≤
      (∑ t : Offset T, coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a nz t) +
      (∑ t : Offset T, coloredSmallValueLoss w g P k Q Csmall cap ds x₀ ell a t.val b) +
      (∑ t : Offset T, coloredReadLoss w g P k ds x₀ ell a t.val b read) +
      (∑ t : Offset T, coloredPoissonLoss w g P k C Csmall cap ds T x₀ ell a b nz t) := by
  simpa only [sum_add_distrib] using sum_le_sum (s := (univ : Finset (Offset T)))
    (fun t _ => coloredLowerOffsetLossLeUpper w g P k Q C Csmall cap cutoff upper ds T primes
      x₀ ell L a b read nz t hL)

private theorem offsetCountBound (ds T : Finset ℕ) (L a : ℕ)
    (f : Offset T → ℕ) (hf : ∀ t, f t ≤ (shiftIncidences ds L a t.val).card) :
    (∑ t : Offset T, f t) ≤ ds.card * L := by
  calc
    _ ≤ ∑ t : Offset T, (shiftIncidences ds L a t.val).card := sum_le_sum (fun t _ => hf t)
    _ = ∑ t ∈ T, (shiftIncidences ds L a t).card := Finset.sum_coe_sort T (fun t => (shiftIncidences ds L a t).card)
    _ ≤ _ := sum_shift_incidences_le ds T L a

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine lower coupled loss mean is bounded by the common actual upper
loss mean and exactly the three additional real lower-landing costs. -/
theorem coloredLowerLossMeanAtClass (w : ℕ → ℕ)
    (g P k Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ) (a : Fin Q) (b : Fin g)
    (read : ℕ → Prop) {N ξ : ℝ}
    (K : ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (hL : ell - x₀ ≤ L)
    (hcover : ∀ dj ∈ incidences ds L, sourceShift dj.1 a.val dj.2 ∈ T) :
    K.law.mean (fun nz => ((∑ t : Offset T,
      coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a.val b read nz t : ℕ) : ℝ)) ≤
      K.law.mean (fun nz => ((∑ t : Offset T,
        coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a.val nz t : ℕ) : ℝ)) +
      ((∑ t : Offset T, coloredSmallValueLoss w g P k Q Csmall cap ds x₀ ell a.val t.val b : ℕ) : ℝ) +
      ((∑ t : Offset T, coloredReadLoss w g P k ds x₀ ell a.val t.val b read : ℕ) : ℝ) +
      K.law.mean (fun nz => ((∑ t : Offset T,
        coloredPoissonLoss w g P k C Csmall cap ds T x₀ ell a.val b nz t : ℕ) : ℝ)) := by
  let M := ds.card * L
  let U := fun nz : ℕ × (Offset T × Fin (C + 1) → ℕ) =>
    ((∑ t : Offset T, coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a.val nz t : ℕ) : ℝ)
  let S : ℝ := ((∑ t : Offset T, coloredSmallValueLoss w g P k Q Csmall cap ds x₀ ell a.val t.val b : ℕ) : ℝ)
  let R : ℝ := ((∑ t : Offset T, coloredReadLoss w g P k ds x₀ ell a.val t.val b read : ℕ) : ℝ)
  let Z := fun nz : ℕ × (Offset T × Fin (C + 1) → ℕ) =>
    ((∑ t : Offset T, coloredPoissonLoss w g P k C Csmall cap ds T x₀ ell a.val b nz t : ℕ) : ℝ)
  let E := fun nz : ℕ × (Offset T × Fin (C + 1) → ℕ) =>
    ((∑ t : Offset T, coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a.val b read nz t : ℕ) : ℝ)
  have hU : Summable (fun nz => K.law.mass nz * U nz) := by
    apply K.law.mean_summable_bounded U (4 * M : ℝ) (fun _ => Nat.cast_nonneg _)
    intro nz
    have h := coloredUpperLossSourceBound (fun _ => True) w g P k Q C cap cutoff upper ds T primes
      L a.val nz hcover (fun n hn => False.elim (hn trivial))
    have hs := upperSourceExceptionCountBound (fun _ => True) w g P k ds L nz.1
    have hb : (∑ t : Offset T,
        coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a.val nz t) ≤ 4 * M := by
      dsimp only [M]
      split_ifs at h <;> omega
    dsimp only [U]
    exact_mod_cast hb
  have hS : Summable (fun nz => K.law.mass nz * S) := K.law.sum.summable.mul_right S
  have hR : Summable (fun nz => K.law.mass nz * R) := K.law.sum.summable.mul_right R
  have hZ : Summable (fun nz => K.law.mass nz * Z nz) := by
    apply K.law.mean_summable_bounded Z (M : ℝ) (fun _ => Nat.cast_nonneg _)
    intro nz
    have hb := offsetCountBound ds T L a.val
      (fun t => coloredPoissonLoss w g P k C Csmall cap ds T x₀ ell a.val b nz t)
      (fun t => by
        have hcard := card_le_card (Active.centralPhaseFiberSubsetFull w g P k ds x₀ ell L a.val t.val b hL)
        unfold coloredPoissonLoss
        split_ifs <;> omega)
    dsimp only [Z, M]
    exact_mod_cast hb
  have hpoint (nz) : E nz ≤ U nz + S + R + Z nz := by
    dsimp only [E, U, S, R, Z]
    exact_mod_cast coloredLowerLossSumLeUpper w g P k Q C Csmall cap cutoff upper ds T primes
      x₀ ell L a.val b read nz hL
  have hsum : Summable (fun nz => K.law.mass nz * (U nz + S + R + Z nz)) := by
    simpa only [mul_add] using ((hU.add hS).add hR).add hZ
  have hE : Summable (fun nz => K.law.mass nz * E nz) :=
    Summable.of_nonneg_of_le (fun nz => mul_nonneg (K.law.nonneg nz) (Nat.cast_nonneg _))
      (fun nz => mul_le_mul_of_nonneg_left (hpoint nz) (K.law.nonneg nz)) hsum
  change K.law.mean E ≤ K.law.mean U + S + R + K.law.mean Z
  calc
    _ ≤ K.law.mean (fun nz => U nz + S + R + Z nz) := K.law.mean_le_mean _ _ hE hsum hpoint
    _ = _ := by
      have hUS : Summable (fun nz => K.law.mass nz * (U nz + S)) := by
        simpa only [mul_add] using hU.add hS
      have hUSR : Summable (fun nz => K.law.mass nz * (U nz + S + R)) := by
        simpa only [mul_add] using (hU.add hS).add hR
      rw [K.law.mean_add _ _ hUSR hZ, K.law.mean_add _ _ hUS hR,
        K.law.mean_add _ _ hU hS, K.law.mean_const, K.law.mean_const]

end LambertDigits.Additive
