import LambertDigits.Additive.NonlinearInnerVoid
import LambertDigits.Arithmetic.Model.IntensityLowerValue

/-! # Exact nonlinear void recovery under one unchanged source coupling -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
coupled nonlinear void is bounded by the original inner-source mean,
literal deleted incidences, the one arithmetic failure and the one full
vector coupling error. The actual rest remains dependent throughout. -/
theorem nonlinearVoidClassRestoration (transform : ℕ → ℕ)
    (cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀p∈primes,omega p≤1) (x₀ ell L : ℕ) (hQ : 0<Q)
    (a : Fin Q) (read : ℕ → Prop) {N ξ : ℝ}
    (K : ColorModelCoupling N ξ Q T primes (valueColor omega 1 primes hC) a)
    (E : ℕ → Prop) (hpos : ∀d∈ds,0<d) (hdQ : ∀d∈ds,d∣Q)
    (honly : ∀p : ℕ,p.Prime → p∣Q → p≤cutoff)
    (hupper : (cutoff : ℝ)≤upper)
    (hwindow : ∀p : ℕ,p∈primes ↔ p.Prime ∧ cutoff<p ∧ (p : ℝ)≤upper)
    (hgood : ∀n : ℕ,Nat.ModEq Q n a.val → ¬E n → ∀t : Offset T,read t.val →
      coloredArithmeticGood omega 1 cap Q cutoff upper n t.val)
    (hcover : ∀d∈ds,∀j∈Icc 1 L,sourceShift d a.val j∈T) :
    K.law.mean (fun nz => emptyProportion
      (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val read nz))≤
      classesMean N Q a.val (fun n =>
        nonlinearInnerVoidMean (fun m => transform (omega m)) ds x₀ ell L n)+
      (∑t∈T,if read t then (0 : ℝ) else (shiftIncidences ds L a.val t).card)/
        (ds.card*(ell-x₀) : ℕ)+
      classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4 := by
  let model := fun nz : ℕ × (Offset T × Fin 2 → ℕ) =>
    emptyProportion (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val read nz)
  let actual := fun nz : ℕ × (Offset T × Fin 2 → ℕ) =>
    emptyProportion (nonlinearSourcePath (fun m => transform (omega m)) ds T x₀ ell L a.val nz.1 read)
  let full := fun nz : ℕ × (Offset T × Fin 2 → ℕ) =>
    emptyProportion (nonlinearSourcePath (fun m => transform (omega m)) ds T x₀ ell L a.val nz.1
      (fun _ => True))
  let D : ℝ := (∑t∈T,if read t then (0 : ℝ) else (shiftIncidences ds L a.val t).card)/
    (ds.card*(ell-x₀) : ℕ)
  have hcoupling : |K.law.mean model-K.law.mean actual|≤
      K.law.eventMass (fun nz => E nz.1 ∨
        weightedPrimeCounts omega T primes nz.1≠collapseColors 1 T nz.2) := by
    apply K.law.mean_global_error model actual _
      (fun nz => empty_proportion_nonneg _) (fun nz => empty_proportion_le_one _)
      (fun nz => empty_proportion_nonneg _) (fun nz => empty_proportion_le_one _)
    intro nz hnz hbad
    have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hnz)).2
    exact congrArg emptyProportion
      (nonlinearModelPathEqSource transform cap Q cutoff upper ds T primes x₀ ell L a.val read nz
        hQ.ne' hpos hdQ hna honly hupper hwindow
        (hgood nz.1 hna (fun h => hbad (Or.inl h)))
        (not_not.mp (fun h => hbad (Or.inr h))))
  have herror := (K.law.event_mass_or_le (fun nz => E nz.1)
    (fun nz => weightedPrimeCounts omega T primes nz.1≠collapseColors 1 T nz.2)).trans
      (add_le_add le_rfl (weightedColorCouplingError omega 1 T primes hC K))
  have hE : K.law.eventMass (fun nz => E nz.1)=
      classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact coloredSourceMean K (fun n => if E n then (1 : ℝ) else 0) 1
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hactual : K.law.mean actual≤K.law.mean full+D := by
    have hf := K.law.mean_summable full (fun nz => empty_proportion_nonneg _) (fun nz => empty_proportion_le_one _)
    have hD := K.law.sum.summable.mul_right D
    calc
      _ ≤ K.law.mean (fun nz => full nz+D) := by
        apply K.law.mean_le_mean _ _
          (K.law.mean_summable actual (fun nz => empty_proportion_nonneg _) (fun nz => empty_proportion_le_one _))
          (by simpa only [mul_add] using hf.add hD)
        intro nz
        exact nonlinearSourceVoidDeletion _ ds T x₀ ell L a.val nz.1 read
      _ = _ := by rw [K.law.mean_add _ _ hf hD,K.law.mean_const]
  have hfull : K.law.mean full=
      classesMean N Q a.val (fun n =>
        nonlinearInnerVoidMean (fun m => transform (omega m)) ds x₀ ell L n) := by
    dsimp only [full]
    simp_rw [nonlinearFullSourceVoidMean _ ds T x₀ ell L a.val _ hpos hcover]
    exact coloredSourceMean K _ 1 (fun n => nonlinearInnerVoidMeanNonneg _ _ _ _ _ _)
      (fun n => nonlinearInnerVoidMeanLeOne _ _ _ _ _ _)
  rw [hE] at herror
  rw [hfull] at hactual
  have h := (le_abs_self (K.law.mean model-K.law.mean actual)).trans (hcoupling.trans herror)
  change K.law.mean model≤_
  dsimp only [D] at hactual
  linarith

end LambertDigits.Additive
