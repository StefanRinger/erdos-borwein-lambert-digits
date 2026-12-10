import LambertDigits.Additive.ColoredPhaseWildLanding
import LambertDigits.Additive.ColoredWildPhaseField
import LambertDigits.Additive.ColoredPhaseExceptionMeans
import LambertDigits.Additive.ColoredPhaseIntensityBounds

/-! # Actual means of the fixed-wild-filtered central landing -/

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

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The separately fixed central wild-filter cost is bounded by the original
AP mean of the same actual exceptional sources. -/
theorem coloredExtraWildPhaseMixtureLe {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes color a)
    (w : ℕ → ℕ) (g P k P₁ k₁ : ℕ) (ds : Finset ℕ)
    (x₀ ell L : ℕ) (b : Fin g) (hL : ell - x₀ ≤ L)
    (hcover : ∀ a : Fin Q, ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a.val b,
      sourceShift dj.1 a.val dj.2 ∈ T) :
    (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
      ((∑ t : Offset T, coloredExtraWildPhaseLoss w g P k P₁ k₁ ds x₀ ell a.val nz.1 t.val b) : ℝ)) ≤
      samplesMean N Q
        (fun n => (Active.fullIncidenceExceptionCount (LambertDigits.Binary.badType P₁ k₁) ds L n : ℝ)) := by
  have hsum (a : Fin Q) (n : ℕ) :
      (∑ t : Offset T, coloredExtraWildPhaseLoss w g P k P₁ k₁ ds x₀ ell a.val n t.val b) =
        ((centralPhaseIncidences w g P k ds x₀ ell a.val b).filter
          (fun dj => LambertDigits.Binary.badType P₁ k₁ (coverIndex dj.1 n + dj.2))).card :=
    centralPhaseFilteredFiberSum w g P k ds T x₀ ell a.val b _ (hcover a)
  simp_rw [← Nat.cast_sum, hsum]
  exact coloredCentralExceptionMixtureLe K (LambertDigits.Binary.badType P₁ k₁) w g P k ds x₀ ell L b hL

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual filtered field uses the same source law and all eight literal
incidence losses, with no truncation of the resulting pair statistic. -/
theorem coloredWildLowerMeanBalance {w : ℕ → ℕ} (hw : additive w)
    (g P k P₁ k₁ Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ) (a : Fin Q) (b : Fin g)
    (read : ℕ → Prop) {N ξ : ℝ}
    (K : ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (hQ : Q ≠ 0) (hL : ell - x₀ ≤ L)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hmargin : (C + Csmall) * cap ≤ x₀)
    (hcover : ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a.val b,
      sourceShift dj.1 a.val dj.2 ∈ T) :
    ((centralPhaseIncidences w g P k ds x₀ ell a.val b).card : ℝ) ≤
      K.law.mean (fun nz => ((∑ t : Offset T,
        (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a.val g b read nz t).card : ℕ) : ℝ)) +
      K.law.mean (fun nz => ((∑ t : Offset T,
        coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a.val b read nz t : ℕ) : ℝ)) +
      K.law.mean (fun nz => ((∑ t : Offset T,
        coloredExtraWildPhaseLoss w g P k P₁ k₁ ds x₀ ell a.val nz.1 t.val b : ℕ) : ℝ)) := by
  let A := (centralPhaseIncidences w g P k ds x₀ ell a.val b).card
  let f := fun nz : ℕ × (Offset T × Fin (C + 1) → ℕ) => ∑ t : Offset T,
    (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a.val g b read nz t).card
  let e := fun nz : ℕ × (Offset T × Fin (C + 1) → ℕ) => ∑ t : Offset T,
    coloredOffsetLoss w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a.val b read nz t
  let v := fun nz : ℕ × (Offset T × Fin (C + 1) → ℕ) => ∑ t : Offset T,
    coloredExtraWildPhaseLoss w g P k P₁ k₁ ds x₀ ell a.val nz.1 t.val b
  have hf (nz) : f nz ≤ T.card * (cells ds x₀ ell).card := by
    calc
      _ ≤ ∑ _t : Offset T, (cells ds x₀ ell).card := by
        apply sum_le_sum
        intro t _
        exact (card_filter_le _ _).trans
          ((card_le_card (coloredPhaseTargetsSubset w ds x₀ ell L Q a.val g b read t.val _)).trans
            (card_filter_le _ _))
      _ = _ := by simp
  have he (nz) : e nz ≤ T.card * (7 * A) := by
    calc
      _ ≤ ∑ _t : Offset T, 7 * A := by
        apply sum_le_sum
        intro t _
        exact (offsetLossBound w g P k Q C Csmall cap cutoff upper ds T primes x₀ ell a.val b read nz t).trans
          (Nat.mul_le_mul_left 7 (card_filter_le _ _))
      _ = _ := by simp
  have hv (nz) : v nz ≤ T.card * A := by
    calc
      _ ≤ ∑ _t : Offset T, A := by
        apply sum_le_sum
        intro t _
        exact (card_filter_le _ _).trans (card_filter_le _ _)
      _ = _ := by simp
  have hlo : (A : ℝ) ≤ K.law.mean (fun nz => (f nz : ℝ)) +
      K.law.mean (fun nz => ((e nz + v nz : ℕ) : ℝ)) := by
    apply lowerNatMeanBalance K.law A (T.card * (cells ds x₀ ell).card)
      (T.card * (7 * A) + T.card * A) f (fun nz => e nz + v nz) hf
      (fun nz => Nat.add_le_add (he nz) (hv nz))
    intro nz hnz
    have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hnz)).2
    have h := coloredWildCentralIncidenceBalance hw g P k P₁ k₁ Q C Csmall cap cutoff upper ds T primes
      x₀ ell L a.val b read nz hQ hL hpos hdQ hperiod hna honly hupper hwindow hmargin hcover
    exact h.trans_eq (Nat.add_assoc _ _ _)
  have hes : Summable (fun nz => K.law.mass nz * (e nz : ℝ)) :=
    K.law.mean_summable_bounded _ (T.card * (7 * A)) (fun _ => Nat.cast_nonneg _)
      (fun nz => by exact_mod_cast he nz)
  have hvs : Summable (fun nz => K.law.mass nz * (v nz : ℝ)) :=
    K.law.mean_summable_bounded _ (T.card * A) (fun _ => Nat.cast_nonneg _)
      (fun nz => by exact_mod_cast hv nz)
  simp_rw [Nat.cast_add] at hlo
  rw [K.law.mean_add _ _ hes hvs] at hlo
  exact hlo.trans_eq (add_assoc _ _ _).symm

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine filtered field intensity is bounded below by the original
central phase mean, up to its actual lower error and the actual AP wild
source count at the separately fixed filter cuts. -/
theorem coloredWildPhaseIntensityLower {w : ℕ → ℕ} (hw : additive w)
    (g P k P₁ k₁ Q C Csmall cap cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ)
    (hQ : 0 < Q) (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀)
    (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (read : Fin Q → ℕ → Prop)
    (hL : ell - x₀ ≤ L) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hmargin : (C + Csmall) * cap ≤ x₀)
    (hcover : ∀ a : Fin Q, ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a.val b,
      sourceShift dj.1 a.val dj.2 ∈ T) :
    periodicCentralIntensity w g P k Q ds x₀ ell b ≤
      (coloredWildPhaseField w P₁ k₁ C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).b +
      coloredLowerLossMean w g P k Q C Csmall cap cutoff upper ds T primes hC x₀ ell b K read +
      samplesMean N Q
        (fun n => (Active.fullIncidenceExceptionCount (LambertDigits.Binary.badType P₁ k₁) ds L n : ℝ)) /
          (phaseCellCount ds x₀ ell g : ℝ) := by
  have hmean (a : Fin Q) := coloredWildLowerMeanBalance hw g P k P₁ k₁ Q C Csmall cap cutoff upper ds T primes hC
    x₀ ell L a b (read a) (K a) hQ.ne' hL hpos hdQ hperiod honly hupper hwindow hmargin (hcover a)
  have hsum := sum_le_sum (s := (univ : Finset (Fin Q))) (fun a _ => hmean a)
  have havg := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Q : ℝ))
  rw [sum_add_distrib, sum_add_distrib, mul_add, mul_add] at havg
  have hprincipal : (1 / (Q : ℝ)) * ∑ a : Fin Q,
      ((centralPhaseIncidences w g P k ds x₀ ell a.val b).card : ℝ) =
        residueAverage Q (fun a => ((centralPhaseIncidences w g P k ds x₀ ell a b).card : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ((centralPhaseIncidences w g P k ds x₀ ell a b).card : ℝ))]
    unfold residueAverage
    ring
  rw [hprincipal] at havg
  have hnorm := div_le_div_of_nonneg_right havg (Nat.cast_nonneg (phaseCellCount ds x₀ ell g))
  rw [add_div, add_div] at hnorm
  have hextra := div_le_div_of_nonneg_right
    (coloredExtraWildPhaseMixtureLe K w g P k P₁ k₁ ds x₀ ell L b hL hcover)
    (Nat.cast_nonneg (phaseCellCount ds x₀ ell g))
  simp_rw [Nat.cast_sum] at hnorm
  have hresult := hnorm.trans (add_le_add le_rfl hextra)
  rw [← coloredWildPhaseIntensityEq w P₁ k₁ C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read] at hresult
  exact hresult

end LambertDigits.Additive
