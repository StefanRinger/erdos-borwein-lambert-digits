import LambertDigits.Additive.ColoredCollisionExpectation
import LambertDigits.Additive.Model.TamePairSources

/-! # The unfiltered phase collision expectation and genuine source windows -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the actual unfiltered model path retains the true word-length pair bound. -/
theorem coloredModelPairStatisticLeLengthIncidences (w : ℕ → ℕ) (C cap : ℕ)
    (upper : ℝ) (ds T : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0<g)
    (hx : x₀≤ell) (hphase : g∣ell-x₀) (a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (hpos : ∀ d∈ds, 0<d) (nz : ℕ × (Offset T × Fin (C+1) → ℕ)) :
    pairStatistic (coloredModelPhasePath w C cap upper ds T x₀ ell L Q
      hg hx hphase a b read nz) ≤ (L : ℝ)*(ds.card*L) := by
  have he : coloredModelPhasePath w C cap upper ds T x₀ ell L Q
      hg hx hphase a b read nz = fun i => coloredPhaseList w ds x₀ ell L Q
        hg hx hphase a b read (coloredOffsetEquiv T i).val
        (weightedColorPath C T nz.2 i+
          coloredRestPath w C cap upper T (fun t => read t.val) nz.1 i) := by
    funext i
    exact (coloredPhaseListAtCoupling w C cap upper ds T x₀ ell L Q hg hx hphase
      a b read nz i).symm
  rw [he]
  exact coloredPhasePairStatisticLeLengthIncidences w ds T x₀ ell L Q hg hx hphase
    a b read hpos _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the full phase pair sum has one unchanged length-times-incidences bound. -/
theorem coloredModelPairSumLeBound (w : ℕ → ℕ) (C cap : ℕ)
    (upper : ℝ) (ds T : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0<g)
    (hx : x₀≤ell) (hphase : g∣ell-x₀) (a : ℕ) (read : ℕ → Prop)
    (hpos : ∀ d∈ds, 0<d) (nz : ℕ × (Offset T × Fin (C+1) → ℕ)) :
    (∑ b : Fin g, pairStatistic (coloredModelPhasePath w C cap upper ds T x₀ ell L Q
      hg hx hphase a b read nz)) ≤ (g : ℝ)*L*(ds.card*L) := by
  calc
    _ ≤ ∑ b : Fin g, (L : ℝ)*(ds.card*L) := sum_le_sum (fun b _ =>
      coloredModelPairStatisticLeLengthIncidences w C cap upper ds T x₀ ell L Q
        hg hx hphase a b read hpos nz)
    _ = _ := by simp; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the unfiltered model pair test counts genuine arithmetic pairs on the
same common arithmetic and coupling event. -/
theorem coloredModelPairSumLeOriginalSources {f : ℕ → ℕ} (hf : additive f)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0<g) (hx : x₀≤ell) (hphase : g∣ell-x₀)
    (a : ℕ) (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C+1) → ℕ))
    (hQ : Q≠0) (hpos : ∀ d∈ds, 0<d) (hdQ : ∀ d∈ds, d∣Q)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p∣Q → p≤cutoff)
    (hupper : (cutoff : ℝ)≤upper)
    (hwindow : ∀ p : ℕ, p∈primes ↔ p.Prime ∧ cutoff<p ∧ (p : ℝ)≤upper ∧ f p≠0)
    (hgood : ∀ t : Offset T, coloredArithmeticGood f C cap Q cutoff upper nz.1 t.val)
    (hmodel : weightedPrimeCounts f T primes nz.1=collapseColors C T nz.2) :
    (∑ b : Fin g, pairStatistic (coloredModelPhasePath f C cap upper ds T x₀ ell L Q
      hg hx hphase a b read nz)) ≤
      ∑ d∈ds, ((orderedSourcePairs f (Ioc (coverIndex d nz.1) (coverIndex d nz.1+L))).card : ℝ) := by
  apply phasePathsPairSumLeSourcePairs f ds T x₀ ell L hg hx hphase a nz.1 hpos
  intro b i
  rw [coloredModelPhasePathEqArithmetic hf C cap Q cutoff upper ds T primes
    x₀ ell L hg hx hphase a b read nz hQ hpos hdQ hna honly hupper hwindow hgood hmodel,
    arithmeticPhasePathEqIte]
  split_ifs <;> simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The unfiltered field's factorial pair statistic is exactly the original
uniform class mean on the same true coupled model paths. -/
theorem coloredPhaseFieldPairMean (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ)
    (ds T primes : Finset ℕ) (hC : ∀ p ∈ primes, w p ≤ C)
    (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀) (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (read : Fin Q → ℕ → Prop) :
    (coloredPhaseField w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).Ptwo =
      (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
        pairStatistic (coloredModelPhasePath w C cap upper ds T x₀ ell L Q hg hx hphase a.val b (read a) nz)) := by
  rw [ReadField.ptwo_eq_weighted,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [coloredPhaseFieldInitialWeight,one_div]
  congr 1
  change (coloredPhaseField w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).expectation a pairStatistic = _
  exact coloredPhaseFieldExpectation w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read a pairStatistic

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all literal phase collision tests in one true residue class transfer to actual source pairs with one bounded common exception. -/
theorem coloredPairClassLeSources {f : ℕ → ℕ} (hf : additive f)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, f p ≤ C) (x₀ ell L : ℕ) (hQ : 0 < Q)
    {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : Fin Q) (read : ℕ → Prop) {N ξ : ℝ}
    (K : ColorModelCoupling N ξ Q T primes (valueColor f C primes hC) a)
    (E : ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ f p ≠ 0)
    (hgood : ∀ n : ℕ, ¬E n → ∀ t : Offset T, coloredArithmeticGood f C cap Q cutoff upper n t.val) :
    K.law.mean (fun nz => ∑ b : Fin g, pairStatistic
      (coloredModelPhasePath f C cap upper ds T x₀ ell L Q hg hx hphase a.val b read nz)) ≤
      classesMean N Q a.val (fun n =>
        ∑ d ∈ ds, ((orderedSourcePairs f (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)) +
      (g : ℝ)*L*(ds.card*L)*(classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4) := by
  let model := fun nz : ℕ × (Offset T × Fin (C+1) → ℕ) => ∑ b : Fin g, pairStatistic
    (coloredModelPhasePath f C cap upper ds T x₀ ell L Q hg hx hphase a.val b read nz)
  let source := fun n : ℕ => ∑ d ∈ ds,
    ((orderedSourcePairs f (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)
  let R : ℝ := (g : ℝ)*L*(ds.card*L)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hsource0 : ∀ n, 0 ≤ source n := fun n => sum_nonneg (fun d hd => Nat.cast_nonneg _)
  have hsourceR : ∀ n, source n ≤ R := by
    intro n
    apply (orderedSourcePairsSumLe f ds L n).trans
    have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
    dsimp [R]
    have hh : (0 : ℝ) ≤ (L : ℝ)*(ds.card*L) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hg') hh]
  have hmodel0 : ∀ nz, 0 ≤ model nz := fun nz => sum_nonneg (fun b hb => pairStatistic_nonneg _)
  have hmodelR : ∀ nz, model nz ≤ R := fun nz =>
    coloredModelPairSumLeBound f C cap upper ds T x₀ ell L Q hg hx hphase a.val read hpos nz
  have hcomp := boundedMeanLeOutsideEvent K.law model (fun nz => source nz.1)
    (fun nz => E nz.1 ∨ weightedPrimeCounts f T primes nz.1 ≠ collapseColors C T nz.2)
    R hmodel0 hmodelR (fun nz => hsource0 nz.1) (fun nz => hsourceR nz.1) (by
      intro nz hnz hbad
      have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hnz)).2
      exact coloredModelPairSumLeOriginalSources hf C cap Q cutoff upper ds T primes
        x₀ ell L hg hx hphase a.val read nz hQ.ne' hpos hdQ hna honly hupper hwindow
        (hgood nz.1 (fun h => hbad (Or.inl h))) (not_not.mp (fun h => hbad (Or.inr h))))
  have herror := (K.law.event_mass_or_le (fun nz => E nz.1)
    (fun nz => weightedPrimeCounts f T primes nz.1 ≠ collapseColors C T nz.2)).trans
      (add_le_add le_rfl (weightedColorCouplingError f C T primes hC K))
  have hE : K.law.eventMass (fun nz => E nz.1) =
      classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact coloredSourceMean K (fun n => if E n then (1 : ℝ) else 0) 1
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  rw [hE] at herror
  rw [coloredSourceMean K source R hsource0 hsourceR] at hcomp
  exact hcomp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herror hR))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the sum of genuine phase-field pair expectations transfers under the original AP mixture, with no offset union for the fixed wild filter. -/
theorem coloredFieldPairSumLeSources {f : ℕ → ℕ} (hf : additive f)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, f p ≤ C) (x₀ ell L : ℕ) (hQ : 0 < Q)
    {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (read : Fin Q → ℕ → Prop) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor f C primes hC) a)
    (E : ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ f p ≠ 0)
    (hgood : ∀ n : ℕ, ¬E n → ∀ t : Offset T, coloredArithmeticGood f C cap Q cutoff upper n t.val) :
    (∑ b : Fin g,
      (coloredPhaseField f C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).Ptwo) ≤
      samplesMean N Q (fun n =>
        ∑ d ∈ ds, ((orderedSourcePairs f (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)) +
      (g : ℝ)*L*(ds.card*L)*(samplesMean N Q (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4) := by
  let R : ℝ := (g : ℝ)*L*(ds.card*L)
  calc
    _ = (1/(Q : ℝ))*∑ a : Fin Q, (K a).law.mean (fun nz => ∑ b : Fin g, pairStatistic
        (coloredModelPhasePath f C cap upper ds T x₀ ell L Q hg hx hphase a.val b (read a) nz)) := by
      simp_rw [coloredPhaseFieldPairMean]
      rw [←mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro a ha
      symm
      apply (K a).law.mean_sum
      intro b
      exact (K a).law.mean_summable_bounded _ ((L : ℝ)*(ds.card*L))
        (fun nz => pairStatistic_nonneg _) (fun nz =>
          coloredModelPairStatisticLeLengthIncidences f C cap upper ds T
            x₀ ell L Q hg hx hphase a.val b (read a) hpos nz)
    _ ≤ (1/(Q : ℝ))*∑ a : Fin Q,
        (classesMean N Q a.val (fun n =>
          ∑ d ∈ ds, ((orderedSourcePairs f (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)) +
         R*(classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun a _ => coloredPairClassLeSources hf C cap Q cutoff upper
        ds T primes hC x₀ ell L hQ hg hx hphase a (read a) (K a) E hpos hdQ honly hupper hwindow hgood)
    _ = _ := by
      have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
      simp only [mul_add,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun a => classesMean N Q a
        (fun n => ∑ d ∈ ds, ((orderedSourcePairs f (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)))]
      rw [Fin.sum_univ_eq_sum_range (fun a => classesMean N Q a (fun n => if E n then (1 : ℝ) else 0))]
      unfold samplesMean R
      field_simp
      <;> ring

end LambertDigits.Additive
#print axioms LambertDigits.Additive.coloredFieldPairSumLeSources
