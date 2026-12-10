import LambertDigits.Additive.ColoredCollisionPairBound
import LambertDigits.Additive.ColoredWildSourceTransfer
import LambertDigits.Additive.ColoredWildPhaseField
import LambertDigits.Additive.ColoredSourceMeans
import LambertDigits.Arithmetic.Model.IntensityLowerValue

/-! # The collision comparison under the unchanged actual arithmetic source -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- A bounded supportwise comparison outside an actual event loses only its actual mass. -/
theorem boundedMeanLeOutsideEvent {A : Type} (p : DiscreteDistribution A)
    (f h : A → ℝ) (E : A → Prop) (R : ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hfR : ∀ a, f a ≤ R)
    (hh0 : ∀ a, 0 ≤ h a) (hhR : ∀ a, h a ≤ R)
    (hle : ∀ a, p.mass a ≠ 0 → ¬E a → f a ≤ h a) :
    p.mean f ≤ p.mean h+R*p.eventMass E := by
  let cut : A → ℝ := fun a => min (f a) (h a)
  have hc0 : ∀ a, 0 ≤ cut a := fun a => le_min (hf0 a) (hh0 a)
  have hcR : ∀ a, cut a ≤ R := fun a => (min_le_left _ _).trans (hfR a)
  have hc := p.mean_global_error_bounded f cut E R hf0 hfR hc0 hcR
    (fun a ha hE => (min_eq_left (hle a ha hE)).symm)
  have hch : p.mean cut ≤ p.mean h := p.mean_le_mean cut h
    (p.mean_summable_bounded cut R hc0 hcR)
    (p.mean_summable_bounded h R hh0 hhR) (fun a => min_le_right _ _)
  have h := (le_abs_self (p.mean f-p.mean cut)).trans hc
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all literal phase collision tests in one true residue class transfer to original source pairs with one bounded common exception. -/
theorem coloredWildPairClassLeSources {f w : ℕ → ℕ} (hf : additive f)
    (P k : ℕ) (hagree : ∀ n : ℕ, 0 < n → ¬LambertDigits.Binary.badType P k n → w n=f n)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, f p ≤ C) (x₀ ell L : ℕ) (hQ : 0 < Q)
    {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : Fin Q) (read : ℕ → Prop) {N ξ : ℝ}
    (K : ColorModelCoupling N ξ Q T primes (valueColor f C primes hC) a)
    (E : ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hP : P ≤ cutoff) (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ f p ≠ 0)
    (hgood : ∀ n : ℕ, ¬E n → ∀ t : Offset T, coloredArithmeticGood f C cap Q cutoff upper n t.val) :
    K.law.mean (fun nz => ∑ b : Fin g, pairStatistic
      (coloredWildModelPhasePath f P k C cap upper ds T x₀ ell L Q hg hx hphase a.val b read nz)) ≤
      classesMean N Q a.val (fun n =>
        ∑ d ∈ ds, ((orderedSourcePairs w (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)) +
      (g : ℝ)*L*(ds.card*L)*(classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4) := by
  let model := fun nz : ℕ × (Offset T × Fin (C+1) → ℕ) => ∑ b : Fin g, pairStatistic
    (coloredWildModelPhasePath f P k C cap upper ds T x₀ ell L Q hg hx hphase a.val b read nz)
  let source := fun n : ℕ => ∑ d ∈ ds,
    ((orderedSourcePairs w (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)
  let R : ℝ := (g : ℝ)*L*(ds.card*L)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hsource0 : ∀ n, 0 ≤ source n := fun n => sum_nonneg (fun d hd => Nat.cast_nonneg _)
  have hsourceR : ∀ n, source n ≤ R := by
    intro n
    apply (orderedSourcePairsSumLe w ds L n).trans
    have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
    dsimp [R]
    have hh : (0 : ℝ) ≤ (L : ℝ)*(ds.card*L) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hg') hh]
  have hmodel0 : ∀ nz, 0 ≤ model nz := fun nz => sum_nonneg (fun b hb => pairStatistic_nonneg _)
  have hmodelR : ∀ nz, model nz ≤ R := fun nz =>
    coloredWildModelPairSumLeBound f P k C cap upper ds T x₀ ell L Q hg hx hphase a.val read hpos nz
  have hcomp := boundedMeanLeOutsideEvent K.law model (fun nz => source nz.1)
    (fun nz => E nz.1 ∨ weightedPrimeCounts f T primes nz.1 ≠ collapseColors C T nz.2)
    R hmodel0 hmodelR (fun nz => hsource0 nz.1) (fun nz => hsourceR nz.1) (by
      intro nz hnz hbad
      have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hnz)).2
      exact coloredWildModelPairSumLeOriginalSources hf P k hagree C cap Q cutoff upper ds T primes
        x₀ ell L hg hx hphase a.val read nz hQ.ne' hpos hdQ hna hP honly hupper hwindow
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
theorem coloredWildFieldPairSumLeSources {f w : ℕ → ℕ} (hf : additive f)
    (P k : ℕ) (hagree : ∀ n : ℕ, 0 < n → ¬LambertDigits.Binary.badType P k n → w n=f n)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, f p ≤ C) (x₀ ell L : ℕ) (hQ : 0 < Q)
    {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (read : Fin Q → ℕ → Prop) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor f C primes hC) a)
    (E : ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hP : P ≤ cutoff) (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ f p ≠ 0)
    (hgood : ∀ n : ℕ, ¬E n → ∀ t : Offset T, coloredArithmeticGood f C cap Q cutoff upper n t.val) :
    (∑ b : Fin g,
      (coloredWildPhaseField f P k C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).Ptwo) ≤
      samplesMean N Q (fun n =>
        ∑ d ∈ ds, ((orderedSourcePairs w (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)) +
      (g : ℝ)*L*(ds.card*L)*(samplesMean N Q (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4) := by
  let R : ℝ := (g : ℝ)*L*(ds.card*L)
  calc
    _ = (1/(Q : ℝ))*∑ a : Fin Q, (K a).law.mean (fun nz => ∑ b : Fin g, pairStatistic
        (coloredWildModelPhasePath f P k C cap upper ds T x₀ ell L Q hg hx hphase a.val b (read a) nz)) := by
      simp_rw [coloredWildPhaseFieldPairMean]
      rw [←mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro a ha
      symm
      apply (K a).law.mean_sum
      intro b
      exact (K a).law.mean_summable_bounded _ ((L : ℝ)*(ds.card*L))
        (fun nz => pairStatistic_nonneg _) (fun nz =>
          coloredWildModelPairStatisticLeLengthIncidences f P k C cap upper ds T
            x₀ ell L Q hg hx hphase a.val b (read a) hpos nz)
    _ ≤ (1/(Q : ℝ))*∑ a : Fin Q,
        (classesMean N Q a.val (fun n =>
          ∑ d ∈ ds, ((orderedSourcePairs w (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)) +
         R*(classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun a _ => coloredWildPairClassLeSources hf P k hagree C cap Q cutoff upper
        ds T primes hC x₀ ell L hQ hg hx hphase a (read a) (K a) E hpos hdQ hP honly hupper hwindow hgood)
    _ = _ := by
      have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
      simp only [mul_add,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun a => classesMean N Q a
        (fun n => ∑ d ∈ ds, ((orderedSourcePairs w (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)))]
      rw [Fin.sum_univ_eq_sum_range (fun a => classesMean N Q a (fun n => if E n then (1 : ℝ) else 0))]
      unfold samplesMean R
      field_simp
      <;> ring

end LambertDigits.Additive
#print axioms LambertDigits.Additive.coloredWildFieldPairSumLeSources
