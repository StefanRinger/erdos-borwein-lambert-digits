import LambertDigits.Additive.ColoredSourceMeans
import LambertDigits.Additive.ColoredPhaseLosses
import LambertDigits.Additive.ColoredPhaseUpper
import LambertDigits.Arithmetic.Model.IntensityLowerValue

/-! # Actual coupled means of the two finite phase balances

Both means use the original coloured coupling and its literal arithmetic
support. All error terms are the concrete seven/four incidence losses
already defined by the finite phase comparisons.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses LambertDigits.Additive.Model
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

private theorem lowerNatMeanBalance {Ω : Type} (p : DiscreteDistribution Ω)
    (A M R : ℕ) (f e : Ω → ℕ) (hf : ∀ ω, f ω ≤ M) (he : ∀ ω, e ω ≤ R)
    (hbalance : ∀ ω, p.mass ω ≠ 0 → A ≤ f ω + e ω) :
    (A : ℝ) ≤ p.mean (fun ω => (f ω : ℝ)) + p.mean (fun ω => (e ω : ℝ)) := by
  have hfs := p.mean_summable_bounded (fun ω => (f ω : ℝ)) M
    (fun _ => Nat.cast_nonneg _) (fun ω => by exact_mod_cast hf ω)
  have hes := p.mean_summable_bounded (fun ω => (e ω : ℝ)) R
    (fun _ => Nat.cast_nonneg _) (fun ω => by exact_mod_cast he ω)
  calc
    _ = p.mean (fun _ => (A : ℝ)) := (p.mean_const _).symm
    _ ≤ p.mean (fun ω => (f ω : ℝ) + (e ω : ℝ)) := by
      apply Summable.tsum_le_tsum _ (p.sum.summable.mul_right (A : ℝ))
        (by simpa only [mul_add] using hfs.add hes)
      intro ω
      by_cases hm : p.mass ω = 0
      · simp only [hm, zero_mul, le_refl]
      · apply mul_le_mul_of_nonneg_left _ (p.nonneg ω)
        change (A : ℝ) ≤ (f ω : ℝ) + (e ω : ℝ)
        exact_mod_cast hbalance ω hm
    _ = _ := p.mean_add _ _ hfs hes

private theorem upperNatMeanBalance {Ω : Type} (p : DiscreteDistribution Ω)
    (A M R : ℕ) (f e : Ω → ℕ) (hf : ∀ ω, f ω ≤ M) (he : ∀ ω, e ω ≤ R)
    (hbalance : ∀ ω, p.mass ω ≠ 0 → f ω ≤ A + e ω) :
    p.mean (fun ω => (f ω : ℝ)) ≤ (A : ℝ) + p.mean (fun ω => (e ω : ℝ)) := by
  have hfs := p.mean_summable_bounded (fun ω => (f ω : ℝ)) M
    (fun _ => Nat.cast_nonneg _) (fun ω => by exact_mod_cast hf ω)
  have hes := p.mean_summable_bounded (fun ω => (e ω : ℝ)) R
    (fun _ => Nat.cast_nonneg _) (fun ω => by exact_mod_cast he ω)
  have hAs := p.sum.summable.mul_right (A : ℝ)
  calc
    _ ≤ p.mean (fun ω => (A : ℝ) + (e ω : ℝ)) := by
      apply Summable.tsum_le_tsum _ hfs (by simpa only [mul_add] using hAs.add hes)
      intro ω
      by_cases hm : p.mass ω = 0
      · simp only [hm, zero_mul, le_refl]
      · apply mul_le_mul_of_nonneg_left _ (p.nonneg ω)
        change (f ω : ℝ) ≤ (A : ℝ) + (e ω : ℝ)
        exact_mod_cast hbalance ω hm
    _ = _ := by rw [p.mean_add _ _ hAs hes, p.mean_const]

private theorem modelTargetCountBound (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q a g : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) :
    (∑ t : Offset T,
      (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t).card) ≤
      T.card * (cells ds x₀ ell).card := by
  calc
    _ ≤ ∑ _t : Offset T, (cells ds x₀ ell).card := by
      apply sum_le_sum
      intro t _
      exact (card_le_card (coloredPhaseTargetsSubset w ds x₀ ell L Q a g b read t.val _)).trans
        (card_filter_le _ _)
    _ = _ := by simp

private theorem offsetLossBound (w : ℕ → ℕ) (g P k Q C Csmall cap cutoff : ℕ)
    (upper : ℝ) (ds T primes : Finset ℕ) (x₀ ell a : ℕ)
    (b : Fin g) (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C + 1) → ℕ))
    (t : Offset T) :
    coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a b read nz t ≤
      7 * (centralPhaseFiber w g P k ds x₀ ell a t.val b).card := by
  have hw : coloredWildPhaseLoss w g P k ds x₀ ell a nz.1 t.val b ≤
      (centralPhaseFiber w g P k ds x₀ ell a t.val b).card := card_filter_le _ _
  have ht : coloredThinPhaseLoss w g P k ds x₀ ell a nz.1 t.val b ≤
      (centralPhaseFiber w g P k ds x₀ ell a t.val b).card := card_filter_le _ _
  have hs : coloredSmallValueLoss w g P k Q Csmall cap ds x₀ ell a t.val b ≤
      (centralPhaseFiber w g P k ds x₀ ell a t.val b).card := card_filter_le _ _
  have hr : coloredReadLoss w g P k ds x₀ ell a t.val b read ≤
      (centralPhaseFiber w g P k ds x₀ ell a t.val b).card := by
    unfold coloredReadLoss
    split_ifs <;> omega
  have hp : coloredPoissonLoss w g P k C Csmall cap ds T x₀ ell a b nz t ≤
      (centralPhaseFiber w g P k ds x₀ ell a t.val b).card := by
    unfold coloredPoissonLoss
    split_ifs <;> omega
  have ha : coloredArithmeticLoss w g P k Q C cap cutoff upper ds x₀ ell a nz.1 t.val b ≤
      (centralPhaseFiber w g P k ds x₀ ell a t.val b).card := by
    unfold coloredArithmeticLoss
    split_ifs <;> omega
  have hc : coloredCouplingLoss w g P k C ds T primes x₀ ell a b nz t ≤
      (centralPhaseFiber w g P k ds x₀ ell a t.val b).card := by
    unfold coloredCouplingLoss
    split_ifs <;> omega
  unfold coloredOffsetLoss
  omega

private theorem upperOffsetLossBound (w : ℕ → ℕ) (g P k Q C cap cutoff : ℕ)
    (upper : ℝ) (ds T primes : Finset ℕ) (L a : ℕ)
    (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (t : Offset T) :
    coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a nz t ≤
      4 * (shiftIncidences ds L a t.val).card := by
  have hw : (coloredFullWildSources P k ds L a nz.1 t.val).card ≤
      (shiftIncidences ds L a t.val).card := card_filter_le _ _
  have ht : (coloredFullThinSources w g P ds L a nz.1 t.val).card ≤
      (shiftIncidences ds L a t.val).card := card_filter_le _ _
  unfold coloredUpperOffsetLoss
  split_ifs <;> omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The central phase source count has its actual coupled lower mean balance,
with exactly the seven explicitly defined original incidence losses. -/
theorem coloredLowerMeanBalance {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ) (a : Fin Q) (b : Fin g)
    (read : ℕ → Prop) {N ξ : ℝ}
    (K : ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (hQ : Q ≠ 0) (hL : ell - x₀ ≤ L)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hmargin : (C + Csmall) * cap ≤ x₀)
    (hcover : ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a.val b,
      sourceShift dj.1 a.val dj.2 ∈ T) :
    ((centralPhaseIncidences w g P k ds x₀ ell a.val b).card : ℝ) ≤
      K.law.mean (fun nz => ((∑ t : Offset T,
        (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a.val g b read nz t).card : ℕ) : ℝ)) +
      K.law.mean (fun nz => ((∑ t : Offset T,
        coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a.val b read nz t : ℕ) : ℝ)) := by
  apply lowerNatMeanBalance K.law _ (T.card * (cells ds x₀ ell).card)
    (T.card * (7 * (centralPhaseIncidences w g P k ds x₀ ell a.val b).card))
  · exact modelTargetCountBound w C cap upper ds T x₀ ell L Q a.val g b read
  · intro nz
    calc
      _ ≤ ∑ _t : Offset T, 7 * (centralPhaseIncidences w g P k ds x₀ ell a.val b).card := by
        apply sum_le_sum
        intro t _
        exact (offsetLossBound w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a.val b read nz t).trans
          (Nat.mul_le_mul_left 7 (card_filter_le _ _))
      _ = _ := by simp
  · intro nz hnz
    have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hnz)).2
    exact coloredCentralIncidenceBalance hw g P k Q C Csmall cap cutoff upper ds T primes
      x₀ ell L a.val b read nz hQ hL hpos hdQ hperiod hna honly hupper hwindow hmargin hcover

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual coupled phase target count has its upper mean balance against
the full positive phase source count and its four concrete losses. -/
theorem coloredUpperMeanBalance {w : ℕ → ℕ} (hw : additive w)
    (g P k Q C cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ) (a : Fin Q) (b : Fin g)
    (read : ℕ → Prop) {N ξ : ℝ}
    (K : ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (hQ : Q ≠ 0) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hcover : ∀ dj ∈ incidences ds L, sourceShift dj.1 a.val dj.2 ∈ T) :
    K.law.mean (fun nz => ((∑ t : Offset T,
      (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a.val g b read nz t).card : ℕ) : ℝ)) ≤
      ((centralPhaseIncidences w g P k ds 0 L a.val b).card : ℝ) +
      K.law.mean (fun nz => ((∑ t : Offset T,
        coloredUpperOffsetLoss w g P k Q C cap cutoff upper ds T primes L a.val nz t : ℕ) : ℝ)) := by
  apply upperNatMeanBalance K.law _ (T.card * (cells ds x₀ ell).card)
    (T.card * (4 * (incidences ds L).card))
  · exact modelTargetCountBound w C cap upper ds T x₀ ell L Q a.val g b read
  · intro nz
    calc
      _ ≤ ∑ _t : Offset T, 4 * (incidences ds L).card := by
        apply sum_le_sum
        intro t _
        exact (upperOffsetLossBound w g P k Q C cap cutoff upper ds T primes L a.val nz t).trans
          (Nat.mul_le_mul_left 4 (card_filter_le _ _))
      _ = _ := by simp
  · intro nz hnz
    have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hnz)).2
    exact coloredPhaseIncidenceUpper hw g P k Q C cap cutoff upper ds T primes
      x₀ ell L a.val b read nz hQ hpos hdQ hperiod hna honly hupper hwindow hcover

end LambertDigits.Additive
