import LambertDigits.Additive.NonlinearPairBounds
import LambertDigits.Additive.ColoredCollisionExpectation

/-! # Nonlinear pair expectations under the unchanged original coupling -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), one actual
coupled class transfers nonlinear pairs to its original source pairs with
only the full coupling error and the actual arithmetic exception. -/
theorem nonlinearPairClassLeSources (transform : ℕ → ℕ)
    (cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀p∈primes,omega p≤1) (x₀ ell L : ℕ) (hQ : 0<Q)
    (a : Fin Q) (read : ℕ → Prop) {N ξ : ℝ}
    (K : ColorModelCoupling N ξ Q T primes (valueColor omega 1 primes hC) a)
    (E : ℕ → Prop) (hpos : ∀d∈ds,0<d) (hdQ : ∀d∈ds,d∣Q)
    (honly : ∀p : ℕ,p.Prime → p∣Q → p≤cutoff)
    (hupper : (cutoff : ℝ)≤upper)
    (hwindow : ∀p : ℕ,p∈primes ↔ p.Prime ∧ cutoff<p ∧ (p : ℝ)≤upper)
    (hgood : ∀n : ℕ,Nat.ModEq Q n a.val → ¬E n → ∀t : Offset T,read t.val →
      coloredArithmeticGood omega 1 cap Q cutoff upper n t.val) :
    K.law.mean (fun nz => pairStatistic
      (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val read nz))≤
      classesMean N Q a.val (fun n => ∑d∈ds,
        ((orderedSourcePairs (fun m => transform (omega m))
          (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ))+
      (L : ℝ)*(ds.card*L)*
        (classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4) := by
  let model := fun nz : ℕ × (Offset T × Fin 2 → ℕ) =>
    pairStatistic (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val read nz)
  let source := fun n : ℕ => ∑d∈ds,
    ((orderedSourcePairs (fun m => transform (omega m))
      (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)
  let R : ℝ := (L : ℝ)*(ds.card*L)
  have hR : 0≤R := by dsimp [R]; positivity
  have hs0 : ∀n,0≤source n := fun _ => sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hsR : ∀n,source n≤R := fun n => orderedSourcePairsSumLe _ ds L n
  have hm0 : ∀nz,0≤model nz := fun _ => pairStatistic_nonneg _
  have hmR : ∀nz,model nz≤R := fun nz =>
    nonlinearModelPairStatisticBound transform cap upper ds T x₀ ell L Q a.val read hpos nz
  have hcomp := boundedMeanLeOutsideEvent K.law model (fun nz => source nz.1)
    (fun nz => E nz.1 ∨ weightedPrimeCounts omega T primes nz.1≠collapseColors 1 T nz.2)
    R hm0 hmR (fun nz => hs0 nz.1) (fun nz => hsR nz.1) (by
      intro nz hnz hbad
      have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hnz)).2
      dsimp only [model,source]
      rw [nonlinearModelPathEqSource transform cap Q cutoff upper ds T primes x₀ ell L a.val read nz
        hQ.ne' hpos hdQ hna honly hupper hwindow
        (hgood nz.1 hna (fun h => hbad (Or.inl h)))
        (not_not.mp (fun h => hbad (Or.inr h)))]
      exact nonlinearSourcePairStatisticLeSources _ ds T x₀ ell L a.val nz.1 read hpos)
  have herror := (K.law.event_mass_or_le (fun nz => E nz.1)
    (fun nz => weightedPrimeCounts omega T primes nz.1≠collapseColors 1 T nz.2)).trans
      (add_le_add le_rfl (weightedColorCouplingError omega 1 T primes hC K))
  have hE : K.law.eventMass (fun nz => E nz.1)=
      classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact coloredSourceMean K (fun n => if E n then (1 : ℝ) else 0) 1
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  rw [hE] at herror
  rw [coloredSourceMean K source R hs0 hsR] at hcomp
  exact hcomp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herror hR))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
nonlinear field pair mean is precisely its original uniform mixture of complete couplings. -/
theorem nonlinearFieldPairMean (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ)
    (ds T primes : Finset ℕ) (hC : ∀p∈primes,omega p≤1)
    (x₀ ell L Q : ℕ) (hQ : 0<Q) {N ξ : ℝ}
    (K : ∀a : Fin Q,ColorModelCoupling N ξ Q T primes (valueColor omega 1 primes hC) a)
    (read : Fin Q → ℕ → Prop) :
    (nonlinearOmegaField transform cap upper ds T primes hC x₀ ell L Q hQ K read).Ptwo=
      (1/(Q : ℝ))*∑a : Fin Q,(K a).law.mean (fun nz =>
        pairStatistic (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val (read a) nz)) := by
  rw [ReadField.ptwo_eq_weighted,mul_sum]
  apply sum_congr rfl
  intro a ha
  change (Q : ℝ)⁻¹*_=(1/(Q : ℝ))*_
  rw [one_div]
  congr 1
  exact nonlinearFieldExpectation transform cap upper ds T primes hC x₀ ell L Q hQ K read a pairStatistic

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
nonlinear field transfers to the original AP source mixture with one global
coupling error, without an additional offset-count factor. -/
theorem nonlinearFieldPairLeSources (transform : ℕ → ℕ)
    (cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀p∈primes,omega p≤1) (x₀ ell L : ℕ) (hQ : 0<Q)
    (read : Fin Q → ℕ → Prop) {N ξ : ℝ}
    (K : ∀a : Fin Q,ColorModelCoupling N ξ Q T primes (valueColor omega 1 primes hC) a)
    (E : ℕ → Prop) (hpos : ∀d∈ds,0<d) (hdQ : ∀d∈ds,d∣Q)
    (honly : ∀p : ℕ,p.Prime → p∣Q → p≤cutoff)
    (hupper : (cutoff : ℝ)≤upper)
    (hwindow : ∀p : ℕ,p∈primes ↔ p.Prime ∧ cutoff<p ∧ (p : ℝ)≤upper)
    (hgood : ∀a : Fin Q,∀n : ℕ,Nat.ModEq Q n a.val → ¬E n → ∀t : Offset T,
      read a t.val → coloredArithmeticGood omega 1 cap Q cutoff upper n t.val) :
    (nonlinearOmegaField transform cap upper ds T primes hC x₀ ell L Q hQ K read).Ptwo≤
      samplesMean N Q (fun n => ∑d∈ds,
        ((orderedSourcePairs (fun m => transform (omega m))
          (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ))+
      (L : ℝ)*(ds.card*L)*(samplesMean N Q (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4) := by
  let R : ℝ := (L : ℝ)*(ds.card*L)
  rw [nonlinearFieldPairMean]
  calc
    _ ≤ (1/(Q : ℝ))*∑a : Fin Q,
        (classesMean N Q a.val (fun n => ∑d∈ds,
          ((orderedSourcePairs (fun m => transform (omega m))
            (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ))+
          R*(classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro a ha
      exact nonlinearPairClassLeSources transform cap Q cutoff upper ds T primes hC x₀ ell L hQ
        a (read a) (K a) E hpos hdQ honly hupper hwindow (hgood a)
    _ = _ := by
      have hQr : (Q : ℝ)≠0 := by exact_mod_cast hQ.ne'
      simp only [mul_add,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun a => classesMean N Q a
        (fun n => ∑d∈ds,((orderedSourcePairs (fun m => transform (omega m))
          (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)))]
      rw [Fin.sum_univ_eq_sum_range (fun a => classesMean N Q a (fun n => if E n then (1 : ℝ) else 0))]
      unfold samplesMean R
      field_simp
      <;> ring

end LambertDigits.Additive
