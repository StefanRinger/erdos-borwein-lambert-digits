import LambertDigits.Additive.ColoredPhaseTestRestoration
import LambertDigits.Additive.ColoredPhaseRestoration

/-! # Two-sided original-source recovery for all bounded phase count tests -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
One original class restores every bounded true count test with the actual
read loss, common arithmetic event, and one full-colour coupling error. -/
theorem coloredPhaseTestClassRestoration {w : ℕ → ℕ} (hw : additive w)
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
    (hcover : ∀ d ∈ ds, ∀ j ∈ Icc 1 L, sourceShift d a.val j ∈ T)
    (φ : ℕ → ℝ) (hφ0 : ∀ n, 0 ≤ φ n) (hφ1 : ∀ n, φ n ≤ 1) :
    |K.law.mean (fun nz => singleCellPathMean
      (coloredModelPhasePath w C cap upper ds T x₀ ell L Q hg hx hphase a.val b read nz) φ) -
      classesMean N Q a.val (fun n => arithmeticPhaseCountMean w ds x₀ ell L n n g b φ)| ≤
        2*phaseReadDeletionCost ds T x₀ ell L a.val g read +
          classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0) + 4/ξ^4 := by
  let model := fun nz : ℕ × (Offset T × Fin (C+1) → ℕ) => singleCellPathMean
    (coloredModelPhasePath w C cap upper ds T x₀ ell L Q hg hx hphase a.val b read nz) φ
  let actual := fun nz : ℕ × (Offset T × Fin (C+1) → ℕ) => singleCellPathMean
    (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a.val nz.1 b read) φ
  let full := fun nz : ℕ × (Offset T × Fin (C+1) → ℕ) => singleCellPathMean
    (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a.val nz.1 b (fun _ => True)) φ
  have hcoupling : |K.law.mean model-K.law.mean actual| ≤
      K.law.eventMass (fun nz => E nz.1 ∨ weightedPrimeCounts w T primes nz.1 ≠ collapseColors C T nz.2) := by
    apply K.law.mean_global_error model actual _
      (fun nz => singleCellPathMeanNonneg _ φ hφ0) (fun nz => singleCellPathMeanLeOne _ φ hφ1)
      (fun nz => singleCellPathMeanNonneg _ φ hφ0) (fun nz => singleCellPathMeanLeOne _ φ hφ1)
    intro nz hnz hbad
    have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hnz)).2
    have he := coloredModelPhasePathEqArithmetic hw C cap Q cutoff upper ds T primes
      x₀ ell L hg hx hphase a.val b read nz hQ.ne' hpos hdQ hna honly hupper hwindow
      (hgood nz.1 (fun h => hbad (Or.inl h))) (not_not.mp (fun h => hbad (Or.inr h)))
    exact congrArg (fun path => singleCellPathMean path φ) he
  have herror := (K.law.event_mass_or_le (fun nz => E nz.1)
    (fun nz => weightedPrimeCounts w T primes nz.1 ≠ collapseColors C T nz.2)).trans
      (add_le_add le_rfl (weightedColorCouplingError w C T primes hC K))
  have hE : K.law.eventMass (fun nz => E nz.1) =
      classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact coloredSourceMean K (fun n => if E n then (1 : ℝ) else 0) 1
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hactual : |K.law.mean actual-K.law.mean full| ≤
      2*phaseReadDeletionCost ds T x₀ ell L a.val g read :=
    originalMeanDifferenceLe K.law actual full _
      (fun nz => singleCellPathMeanNonneg _ φ hφ0) (fun nz => singleCellPathMeanLeOne _ φ hφ1)
      (fun nz => singleCellPathMeanNonneg _ φ hφ0) (fun nz => singleCellPathMeanLeOne _ φ hφ1)
      (fun nz => arithmeticPhaseTestDeletion w ds T x₀ ell L hg hx hphase a.val nz.1 b read φ hφ0 hφ1)
  have hfull : K.law.mean full =
      classesMean N Q a.val (fun n => arithmeticPhaseCountMean w ds x₀ ell L n n g b φ) := by
    rw [← coloredSourceMean K _ 1
      (fun n => arithmeticPhaseCountMeanNonneg w ds x₀ ell L n n g b φ hφ0)
      (fun n => arithmeticPhaseCountMeanLeOne w ds x₀ ell L n n hg hx hphase b φ hφ1)]
    unfold DiscreteDistribution.mean
    apply tsum_congr
    intro nz
    by_cases hm : K.law.mass nz = 0
    · simp only [hm,zero_mul]
    · have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hm)).2
      congr 1
      exact (fullArithmeticPhaseCountMean w ds T x₀ ell L hg hx hphase a.val nz.1 b φ hpos hcover).trans
        (arithmeticPhaseCountMeanAtSource w ds x₀ ell L Q nz.1 a.val g b φ hpos hdQ hgQ hna)
  rw [hE] at herror
  change |K.law.mean model-_| ≤ _
  rw [← hfull]
  calc
    _ ≤ |K.law.mean model-K.law.mean actual| +
        |K.law.mean actual-K.law.mean full| := abs_sub_le _ _ _
    _ ≤ _ := by linarith [hcoupling.trans herror]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine field restores every [0,1] count test under the unchanged
uniform AP law; all lists, remainders and coupling remain the actual ones. -/
theorem coloredPhaseTestRestoration {w : ℕ → ℕ} (hw : additive w)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ) (hQ : 0 < Q)
    {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (b : Fin g) (read : Fin Q → ℕ → Prop) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (E : ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hgQ : ∀ d ∈ ds, g ∣ Q/d)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hgood : ∀ n : ℕ, ¬E n → ∀ t : Offset T, coloredArithmeticGood w C cap Q cutoff upper n t.val)
    (hcover : ∀ a : Fin Q, ∀ d ∈ ds, ∀ j ∈ Icc 1 L, sourceShift d a.val j ∈ T)
    (φ : ℕ → ℝ) (hφ0 : ∀ n, 0 ≤ φ n) (hφ1 : ∀ n, φ n ≤ 1) :
    |singleCellTestMean
      (coloredPhaseField w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read) φ -
      samplesMean N Q (fun n => arithmeticPhaseCountMean w ds x₀ ell L n n g b φ)| ≤
        2*phaseReadDeletionMean ds T x₀ ell L Q g read +
          samplesMean N Q (fun n => if E n then (1 : ℝ) else 0) + 4/ξ^4 := by
  have hclass (a : Fin Q) := coloredPhaseTestClassRestoration hw C cap Q cutoff upper ds T primes
    hC x₀ ell L hQ hg hx hphase a b (read a) (K a) E hpos hdQ hgQ honly hupper hwindow
    hgood (hcover a) φ hφ0 hφ1
  have havg (f : ℕ → ℝ) :
      (1 / (Q : ℝ)) * ∑ a : Fin Q, classesMean N Q a.val f = samplesMean N Q f := by
    rw [Fin.sum_univ_eq_sum_range (fun a => classesMean N Q a f)]
    rfl
  have hconst : (1 / (Q : ℝ)) * ∑ _a : Fin Q, (4 / ξ^4) = 4/ξ^4 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    field_simp
  rw [coloredPhaseFieldTestMean,← havg]
  rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(Q : ℝ))]
  calc
    _ ≤ (1/(Q : ℝ)) * ∑ a : Fin Q,
        |(K a).law.mean (fun nz => singleCellPathMean
          (coloredModelPhasePath w C cap upper ds T x₀ ell L Q hg hx hphase a.val b (read a) nz) φ) -
          classesMean N Q a.val (fun n => arithmeticPhaseCountMean w ds x₀ ell L n n g b φ)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1/(Q : ℝ)) * ∑ a : Fin Q,
        (2*phaseReadDeletionCost ds T x₀ ell L a.val g (read a) +
          classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0) + 4/ξ^4) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => hclass a)) (by positivity)
    _ = _ := by
      simp only [sum_add_distrib,mul_add]
      rw [havg,hconst]
      unfold phaseReadDeletionMean
      rw [← mul_sum]
      ring

end LambertDigits.Additive
