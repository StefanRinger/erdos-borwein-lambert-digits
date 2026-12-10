import LambertDigits.Additive.ColoredSourceMeans
import LambertDigits.Additive.ColoredPhaseLosses
import LambertDigits.Additive.ColoredPhaseUpper
import LambertDigits.Additive.ActiveIncidenceExceptions

/-! # Actual incidence exception means for the coloured phase field

The lower and upper phase comparisons count the same literal arithmetic
ceiling sources. Their means are taken under the genuine coloured coupling
and then under the original uniform residue mixture. No offset union and
no independence of the remainder occur in these transfers.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal full exceptional source count never exceeds the full positive
incidence budget. -/
theorem fullExceptionCountLe (E : ℕ → Prop) (ds : Finset ℕ) (L n : ℕ) :
    Active.fullIncidenceExceptionCount E ds L n ≤ ds.card * L := by
  unfold Active.fullIncidenceExceptionCount
  simpa using card_le_card (filter_subset
    (fun dj : ℕ × ℕ => E (coverIndex dj.1 n + dj.2)) (ds.product (Icc 1 L)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Central phase exceptions are a genuine subset of the full positive source
exceptions at the same actual source point. -/
theorem centralPhaseExceptionsLeFull (E : ℕ → Prop) (w : ℕ → ℕ)
    (g P k : ℕ) (ds : Finset ℕ) (x₀ ell L a n : ℕ) (b : Fin g)
    (hL : ell - x₀ ≤ L) :
    (((centralPhaseIncidences w g P k ds x₀ ell a b).filter
      (fun dj => E (coverIndex dj.1 n + dj.2))).card) ≤
      Active.fullIncidenceExceptionCount E ds L n := by
  apply card_le_card
  intro dj hdj
  rcases mem_filter.mp hdj with ⟨hc, hE⟩
  have hc' := (mem_filter.mp hc).1
  rcases mem_product.mp hc' with ⟨hd, hj⟩
  have hj' := mem_Ioc.mp hj
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hd, mem_Icc.mpr ⟨by omega, hj'.2.trans hL⟩⟩, hE⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true coupled central exception mean is controlled by the original AP
mean of the full source exception count. -/
theorem coloredCentralExceptionMeanLe {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    {a : Fin Q} (K : ColorModelCoupling N ξ Q T primes color a)
    (E : ℕ → Prop) (w : ℕ → ℕ) (g P k : ℕ) (ds : Finset ℕ)
    (x₀ ell L : ℕ) (b : Fin g) (hL : ell - x₀ ≤ L) :
    K.law.mean (fun nz =>
      ((((centralPhaseIncidences w g P k ds x₀ ell a.val b).filter
        (fun dj => E (coverIndex dj.1 nz.1 + dj.2))).card) : ℝ)) ≤
      classesMean N Q a.val
        (fun n => (Active.fullIncidenceExceptionCount E ds L n : ℝ)) := by
  apply coloredMeanLeSourceMean K _ _ (ds.card * L : ℝ)
  · intro nz
    positivity
  · intro nz
    exact_mod_cast (centralPhaseExceptionsLeFull E w g P k ds x₀ ell L a.val nz.1 b hL).trans
      (fullExceptionCountLe E ds L nz.1)
  · intro n
    positivity
  · intro n
    exact_mod_cast fullExceptionCountLe E ds L n
  · intro nz _
    exact_mod_cast centralPhaseExceptionsLeFull E w g P k ds x₀ ell L a.val nz.1 b hL

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Uniform class averaging of the actual central exception count retains the
original sample mean and introduces no number-of-offsets factor. -/
theorem coloredCentralExceptionMixtureLe {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes color a)
    (E : ℕ → Prop) (w : ℕ → ℕ) (g P k : ℕ) (ds : Finset ℕ)
    (x₀ ell L : ℕ) (b : Fin g) (hL : ell - x₀ ≤ L) :
    (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
      ((((centralPhaseIncidences w g P k ds x₀ ell a.val b).filter
        (fun dj => E (coverIndex dj.1 nz.1 + dj.2))).card) : ℝ)) ≤
      samplesMean N Q
        (fun n => (Active.fullIncidenceExceptionCount E ds L n : ℝ)) := by
  calc
    _ ≤ (1 / (Q : ℝ)) * ∑ a : Fin Q, classesMean N Q a.val
        (fun n => (Active.fullIncidenceExceptionCount E ds L n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun a _ => coloredCentralExceptionMeanLe (K a) E w g P k ds x₀ ell L b hL)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range
        (fun a => classesMean N Q a (fun n => (Active.fullIncidenceExceptionCount E ds L n : ℝ)))]
      rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Summed actual central wild losses have their direct uniform AP bound. -/
theorem coloredWildPhaseMixtureLe {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes color a)
    (w : ℕ → ℕ) (g P k : ℕ) (ds : Finset ℕ) (x₀ ell L : ℕ) (b : Fin g)
    (hL : ell - x₀ ≤ L)
    (hcover : ∀ a : Fin Q, ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a.val b,
      sourceShift dj.1 a.val dj.2 ∈ T) :
    (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
      ((∑ t : Offset T, coloredWildPhaseLoss w g P k ds x₀ ell a.val nz.1 t.val b) : ℝ)) ≤
      samplesMean N Q
        (fun n => (Active.fullIncidenceExceptionCount (LambertDigits.Binary.badType P k) ds L n : ℝ)) := by
  have hsum (a : Fin Q) (n : ℕ) :=
    coloredWildPhaseLossSum w g P k ds T x₀ ell a.val n b (hcover a)
  simp_rw [← Nat.cast_sum, hsum]
  exact coloredCentralExceptionMixtureLe K (LambertDigits.Binary.badType P k) w g P k ds x₀ ell L b hL

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Summed actual central thin-prime losses have their direct uniform AP bound. -/
theorem coloredThinPhaseMixtureLe {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes color a)
    (w : ℕ → ℕ) (g P k : ℕ) (ds : Finset ℕ) (x₀ ell L : ℕ) (b : Fin g)
    (hL : ell - x₀ ≤ L)
    (hcover : ∀ a : Fin Q, ∀ dj ∈ centralPhaseIncidences w g P k ds x₀ ell a.val b,
      sourceShift dj.1 a.val dj.2 ∈ T) :
    (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
      ((∑ t : Offset T, coloredThinPhaseLoss w g P k ds x₀ ell a.val nz.1 t.val b) : ℝ)) ≤
      samplesMean N Q
        (fun n => (Active.fullIncidenceExceptionCount (exceptionalPrimeSource w g P) ds L n : ℝ)) := by
  have hsum (a : Fin Q) (n : ℕ) :=
    coloredThinPhaseLossSum w g P k ds T x₀ ell a.val n b (hcover a)
  simp_rw [← Nat.cast_sum, hsum]
  exact coloredCentralExceptionMixtureLe K (exceptionalPrimeSource w g P) w g P k ds x₀ ell L b hL

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full positive wild loss mixture is exactly its original arithmetic
source-count mean. -/
theorem coloredFullWildMixtureEq {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes color a)
    (P k : ℕ) (ds : Finset ℕ) (L : ℕ)
    (hcover : ∀ a : Fin Q, ∀ dj ∈ incidences ds L, sourceShift dj.1 a.val dj.2 ∈ T) :
    (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
      ((∑ t : Offset T, (coloredFullWildSources P k ds L a.val nz.1 t.val).card) : ℝ)) =
      samplesMean N Q
        (fun n => (Active.fullIncidenceExceptionCount (LambertDigits.Binary.badType P k) ds L n : ℝ)) := by
  have hsum (a : Fin Q) (n : ℕ) :=
    coloredFullWildSourcesSum P k ds T L a.val n (hcover a)
  simp_rw [← Nat.cast_sum, hsum]
  change (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean
    (fun nz => (Active.fullIncidenceExceptionCount (LambertDigits.Binary.badType P k) ds L nz.1 : ℝ)) = _
  exact coloredSourceMixtureMean K
    (fun n => (Active.fullIncidenceExceptionCount (LambertDigits.Binary.badType P k) ds L n : ℝ))
    (ds.card * L : ℝ) (fun _ => Nat.cast_nonneg _)
    (fun n => by exact_mod_cast fullExceptionCountLe (LambertDigits.Binary.badType P k) ds L n)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full positive thin-prime loss mixture is exactly its original
arithmetic source-count mean. -/
theorem coloredFullThinMixtureEq {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes color a)
    (w : ℕ → ℕ) (g P : ℕ) (ds : Finset ℕ) (L : ℕ)
    (hcover : ∀ a : Fin Q, ∀ dj ∈ incidences ds L, sourceShift dj.1 a.val dj.2 ∈ T) :
    (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
      ((∑ t : Offset T, (coloredFullThinSources w g P ds L a.val nz.1 t.val).card) : ℝ)) =
      samplesMean N Q
        (fun n => (Active.fullIncidenceExceptionCount (exceptionalPrimeSource w g P) ds L n : ℝ)) := by
  have hsum (a : Fin Q) (n : ℕ) :=
    coloredFullThinSourcesSum w g P ds T L a.val n (hcover a)
  simp_rw [← Nat.cast_sum, hsum]
  change (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean
    (fun nz => (Active.fullIncidenceExceptionCount (exceptionalPrimeSource w g P) ds L nz.1 : ℝ)) = _
  exact coloredSourceMixtureMean K
    (fun n => (Active.fullIncidenceExceptionCount (exceptionalPrimeSource w g P) ds L n : ℝ))
    (ds.card * L : ℝ) (fun _ => Nat.cast_nonneg _)
    (fun n => by exact_mod_cast fullExceptionCountLe (exceptionalPrimeSource w g P) ds L n)

end LambertDigits.Additive
