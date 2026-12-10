import LambertDigits.Additive.ColoredPhaseLowerExtras

/-! # Exact lower-loss means before the active parameters are substituted -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual weighted Poisson boundary cost is averaged with its incidence
weights; no union over the growing offset family is taken. -/
theorem coloredPoissonLossMeanLe (w : ℕ → ℕ)
    (g P k Q C Csmall cap : ℕ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ) (a : Fin Q) (b : Fin g)
    {N ξ : ℝ} (K : ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (hL : ell - x₀ ≤ L) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (htail : ∀ t : Offset T, K.law.eventMass
      (fun nz => x₀ - (C + Csmall) * cap < collapseColors C T nz.2 t) ≤ ρ) :
    K.law.mean (fun nz => ((∑ t : Offset T,
      coloredPoissonLoss w g P k C Csmall cap ds T x₀ ell a.val b nz t : ℕ) : ℝ)) ≤
      ((ds.card : ℝ) * L) * ρ := by
  let weight (t : Offset T) : ℝ := (centralPhaseFiber w g P k ds x₀ ell a.val t.val b).card
  let E (t : Offset T) (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) : Prop :=
    x₀ - (C + Csmall) * cap < collapseColors C T nz.2 t
  have hterm (nz) (t : Offset T) :
      (coloredPoissonLoss w g P k C Csmall cap ds T x₀ ell a.val b nz t : ℝ) =
        if E t nz then weight t else 0 := by
    by_cases h : collapseColors C T nz.2 t ≤ x₀ - (C + Csmall) * cap
    · simp only [coloredPoissonLoss, if_pos h, E, if_neg (not_lt_of_ge h), Nat.cast_zero]
    · simp only [coloredPoissonLoss, if_neg h, E, if_pos (lt_of_not_ge h), weight]
  have hs (t : Offset T) : Summable (fun nz => K.law.mass nz *
      (if E t nz then weight t else 0)) := by
    apply K.law.mean_summable_bounded _ (weight t)
    · intro nz
      dsimp only [weight]
      split_ifs <;> positivity
    · intro nz
      split_ifs
      · exact le_rfl
      · exact Nat.cast_nonneg _
  have hweights : (∑ t : Offset T, weight t) ≤ (ds.card : ℝ) * L := by
    calc
      _ ≤ ∑ t : Offset T, ((shiftIncidences ds L a.val t.val).card : ℝ) :=
        sum_le_sum (fun t _ => Nat.cast_le.mpr
          (card_le_card (Active.centralPhaseFiberSubsetFull w g P k ds x₀ ell L a.val t.val b hL)))
      _ = ∑ t ∈ T, ((shiftIncidences ds L a.val t).card : ℝ) :=
        sum_coe_sort T (fun t => ((shiftIncidences ds L a.val t).card : ℝ))
      _ ≤ _ := by exact_mod_cast sum_shift_incidences_le ds T L a.val
  calc
    _ = K.law.mean (fun nz => ∑ t : Offset T, if E t nz then weight t else 0) := by
      congr 1
      funext nz
      simp only [Nat.cast_sum, hterm]
    _ = ∑ t : Offset T, K.law.mean (fun nz => if E t nz then weight t else 0) :=
      K.law.mean_sum _ hs
    _ = ∑ t : Offset T, weight t * K.law.eventMass (E t) := by
      apply sum_congr rfl
      intro t _
      unfold DiscreteDistribution.mean DiscreteDistribution.eventMass
      rw [← tsum_mul_left]
      apply tsum_congr
      intro nz
      by_cases h : E t nz
      <;> simp only [h, ite_true, ite_false, mul_zero, zero_mul] <;> ring
    _ ≤ ∑ t : Offset T, weight t * ρ :=
      sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (htail t) (Nat.cast_nonneg _))
    _ = (∑ t : Offset T, weight t) * ρ := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hweights hρ

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual normalized lower loss is bounded by the actual upper loss and
the original-class small-value/read costs plus the incidence-weighted tail. -/
theorem coloredLowerLossMeanLeExtras (w : ℕ → ℕ)
    (g P k Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ) (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (read : Fin Q → ℕ → Prop) (hQ : 0 < Q) (hL : ell - x₀ ≤ L)
    (hcover : ∀ a : Fin Q, ∀ dj ∈ incidences ds L, sourceShift dj.1 a.val dj.2 ∈ T)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (htail : ∀ (a : Fin Q) (t : Offset T), (K a).law.eventMass
      (fun nz => x₀ - (C + Csmall) * cap < collapseColors C T nz.2 t) ≤ ρ) :
    coloredLowerLossMean w g P k Q C Csmall cap cutoff upper ds T primes hC x₀ ell b K read ≤
      coloredUpperLossMean w g P k Q C cap cutoff upper ds T primes hC x₀ ell L K +
      ((1 / (Q : ℝ)) * ∑ a : Fin Q, ∑ t : Offset T,
        (coloredSmallValueLoss w g P k Q Csmall cap ds x₀ ell a.val t.val b : ℝ)) /
          (phaseCellCount ds x₀ ell g : ℝ) +
      ((1 / (Q : ℝ)) * ∑ a : Fin Q, ∑ t : Offset T,
        (coloredReadLoss w g P k ds x₀ ell a.val t.val b (read a) : ℝ)) /
          (phaseCellCount ds x₀ ell g : ℝ) +
      (((ds.card : ℝ) * L) / (phaseCellCount ds x₀ ell g : ℝ)) * ρ := by
  have hmean (a : Fin Q) :=
    (coloredLowerLossMeanAtClass w g P k Q C Csmall cap cutoff upper ds T primes hC
      x₀ ell L a b (read a) (K a) hL (hcover a)).trans
      (add_le_add le_rfl (coloredPoissonLossMeanLe w g P k Q C Csmall cap ds T primes hC
        x₀ ell L a b (K a) hL ρ hρ (htail a)))
  simp_rw [Nat.cast_sum] at hmean
  have hsum := sum_le_sum (s := (univ : Finset (Fin Q))) (fun a _ => hmean a)
  have havg := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Q : ℝ))
  have hnorm := div_le_div_of_nonneg_right havg (Nat.cast_nonneg (phaseCellCount ds x₀ ell g))
  have hq : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp only [sum_add_distrib, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, add_div] at hnorm
  unfold coloredLowerLossMean coloredUpperLossMean
  convert hnorm using 1 <;> ring_nf
  field_simp
  ring

end LambertDigits.Additive
