import LambertDigits.Additive.ColoredPhaseRestorationSource
import LambertDigits.Arithmetic.Model.IntensityLowerValue

/-! # Exact original-source void recovery with the actual dependent rest -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal number of deleted inner incidences per original phase cell. -/
def phaseReadDeletionCost (ds T : Finset ℕ) (x₀ ell L a g : ℕ) (read : ℕ → Prop) : ℝ :=
  (∑ t ∈ T, if read t then (0 : ℝ) else (shiftIncidences ds L a t).card) /
    (phaseCellCount ds x₀ ell g : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Inner arithmetic void proportions are always nonnegative. -/
theorem arithmeticPhaseInnerMeanNonneg (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n g : ℕ) (b : Fin g) :
    0 ≤ arithmeticPhaseInnerMean w ds x₀ ell L a n g b := by
  unfold arithmeticPhaseInnerMean
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun dx hdx => by split_ifs <;> norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The unchanged exact phase normalization makes the inner void test bounded by one. -/
theorem arithmeticPhaseInnerMeanLeOne (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (b : Fin g) :
    arithmeticPhaseInnerMean w ds x₀ ell L a n g b ≤ 1 := by
  have hs : (∑ dx ∈ phaseCells ds x₀ ell a g b,
      if arithmeticInnerVoid w (coverIndex dx.1 n) L dx.2 then (1 : ℝ) else 0) ≤
      (phaseCellCount ds x₀ ell g : ℝ) := by
    calc
      _ ≤ ∑ _dx ∈ phaseCells ds x₀ ell a g b, (1 : ℝ) :=
        sum_le_sum fun dx hdx => by split_ifs <;> norm_num
      _ = _ := by simp only [sum_const,nsmul_eq_mul,mul_one,phaseCellsCard ds x₀ ell a hg hx hphase b,phaseCellCount]
  exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans (div_self_le_one _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Deleted arithmetic reads cost their genuine incidence total after exact phase normalization. -/
theorem arithmeticPhaseVoidDeletionNormalized (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (a n : ℕ) (b : Fin g) (read : ℕ → Prop) :
    emptyProportion (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b read) ≤
      emptyProportion (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True)) +
        phaseReadDeletionCost ds T x₀ ell L a g read := by
  have h := arithmeticPhaseVoidDeletion w ds T x₀ ell L hg hx hphase a n b read
  have hr : ((emptyCells (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b read)).card : ℝ) ≤
      (emptyCells (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True))).card +
      ∑ i : Fin T.card, if read (coloredOffsetEquiv T i).val then (0 : ℝ) else
        (shiftIncidences ds L a (coloredOffsetEquiv T i).val).card := by exact_mod_cast h
  have he : (∑ i : Fin T.card, if read (coloredOffsetEquiv T i).val then (0 : ℝ) else
      (shiftIncidences ds L a (coloredOffsetEquiv T i).val).card) =
      ∑ t ∈ T, if read t then (0 : ℝ) else (shiftIncidences ds L a t).card := by
    calc
      _ = ∑ t : Offset T, if read t.val then (0 : ℝ) else (shiftIncidences ds L a t.val).card :=
        Fintype.sum_equiv (coloredOffsetEquiv T) _ _ (fun _ => rfl)
      _ = _ := Finset.sum_coe_sort T
        (fun t => if read t then (0 : ℝ) else (shiftIncidences ds L a t).card)
  rw [he] at hr
  exact (div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)).trans_eq (add_div _ _ _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The real coupled phase void in one original class is bounded by the actual
inner arithmetic phase mean, literal read deletion, common arithmetic
failure and one full-colour coupling error. -/
theorem coloredPhaseVoidClassRestoration {w : ℕ → ℕ} (hw : additive w)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ) (hQ : 0 < Q)
    {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : Fin Q) (b : Fin g) (read : ℕ → Prop) {N ξ : ℝ}
    (K : ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (E : ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hgQ : ∀ d ∈ ds, g ∣ Q/d)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hgood : ∀ n : ℕ, ¬E n → ∀ t : Offset T, coloredArithmeticGood w C cap Q cutoff upper n t.val)
    (hcover : ∀ d ∈ ds, ∀ j ∈ Icc 1 L, sourceShift d a.val j ∈ T) :
    K.law.mean (fun nz => emptyProportion
      (coloredModelPhasePath w C cap upper ds T x₀ ell L Q hg hx hphase a.val b read nz)) ≤
      classesMean N Q a.val (fun n => arithmeticPhaseInnerMean w ds x₀ ell L n n g b) +
        phaseReadDeletionCost ds T x₀ ell L a.val g read +
        classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0) + 4/ξ^4 := by
  let model := fun nz : ℕ × (Offset T × Fin (C+1) → ℕ) => emptyProportion
    (coloredModelPhasePath w C cap upper ds T x₀ ell L Q hg hx hphase a.val b read nz)
  let actual := fun nz : ℕ × (Offset T × Fin (C+1) → ℕ) => emptyProportion
    (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a.val nz.1 b read)
  let full := fun nz : ℕ × (Offset T × Fin (C+1) → ℕ) => emptyProportion
    (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a.val nz.1 b (fun _ => True))
  let D := phaseReadDeletionCost ds T x₀ ell L a.val g read
  have hcoupling : |K.law.mean model-K.law.mean actual| ≤
      K.law.eventMass (fun nz => E nz.1 ∨ weightedPrimeCounts w T primes nz.1 ≠ collapseColors C T nz.2) := by
    apply K.law.mean_global_error model actual _
      (fun nz => empty_proportion_nonneg _) (fun nz => empty_proportion_le_one _)
      (fun nz => empty_proportion_nonneg _) (fun nz => empty_proportion_le_one _)
    intro nz hnz hbad
    have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hnz)).2
    have he := coloredModelPhasePathEqArithmetic hw C cap Q cutoff upper ds T primes
      x₀ ell L hg hx hphase a.val b read nz hQ.ne' hpos hdQ hna honly hupper hwindow
      (hgood nz.1 (fun h => hbad (Or.inl h))) (not_not.mp (fun h => hbad (Or.inr h)))
    exact congrArg emptyProportion he
  have herror := (K.law.event_mass_or_le (fun nz => E nz.1)
    (fun nz => weightedPrimeCounts w T primes nz.1 ≠ collapseColors C T nz.2)).trans
      (add_le_add le_rfl (weightedColorCouplingError w C T primes hC K))
  have hE : K.law.eventMass (fun nz => E nz.1) =
      classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact coloredSourceMean K (fun n => if E n then (1 : ℝ) else 0) 1
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hactual : K.law.mean actual ≤ K.law.mean full + D := by
    have hfull := K.law.mean_summable full (fun nz => empty_proportion_nonneg _) (fun nz => empty_proportion_le_one _)
    have hD := K.law.sum.summable.mul_right D
    calc
      _ ≤ K.law.mean (fun nz => full nz + D) := by
        apply K.law.mean_le_mean _ _
          (K.law.mean_summable actual (fun nz => empty_proportion_nonneg _) (fun nz => empty_proportion_le_one _))
          (by simpa only [mul_add] using hfull.add hD)
        intro nz
        exact arithmeticPhaseVoidDeletionNormalized w ds T x₀ ell L hg hx hphase a.val nz.1 b read
      _ = _ := by rw [K.law.mean_add _ _ hfull hD,K.law.mean_const]
  have hfull : K.law.mean full =
      classesMean N Q a.val (fun n => arithmeticPhaseInnerMean w ds x₀ ell L n n g b) := by
    rw [← coloredSourceMean K _ 1
      (fun n => arithmeticPhaseInnerMeanNonneg w ds x₀ ell L n n g b)
      (fun n => arithmeticPhaseInnerMeanLeOne w ds x₀ ell L n n hg hx hphase b)]
    unfold DiscreteDistribution.mean
    apply tsum_congr
    intro nz
    by_cases hm : K.law.mass nz = 0
    · simp only [hm,zero_mul]
    · have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hm)).2
      congr 1
      exact (fullArithmeticPhaseVoidMean w ds T x₀ ell L hg hx hphase a.val nz.1 b hcover).trans
        (arithmeticPhaseInnerMeanAtSource w ds x₀ ell L Q nz.1 a.val g b hpos hdQ hgQ hna)
  rw [hE] at herror
  rw [hfull] at hactual
  have h := (le_abs_self (K.law.mean model-K.law.mean actual)).trans (hcoupling.trans herror)
  change K.law.mean model ≤ _
  dsimp only [D] at hactual
  linarith

end LambertDigits.Additive
